"""
People & Culture: Streamlit App
===============================
Run on your computer:
    pip install -r requirements.txt
    streamlit run app.py

Where data is saved
-------------------
Categories, settings, admins and send history go through ONE storage layer:

  * GitHub        if GITHUB_DATA_REPO and GITHUB_DATA_TOKEN are in Streamlit secrets.
                  Must be a private repo, separate from the one that holds this code.
  * Google Sheet  if GSHEET_URL and [gcp_service_account] are in Streamlit secrets.
  * data/ folder  otherwise. Fine when the app runs on your own computer or server.

Streamlit Cloud wipes local files on restart, so use GitHub or a Google Sheet there.
Tokens and passwords are never written to GitHub or the Google Sheet. See SETUP.md.

Slack bot scopes: chat:write, users:read, users:read.email, im:write,
                  files:write (only for attachments)
"""

from __future__ import annotations

import base64
import gzip
import hashlib
import hmac
import io
import json
import os
import re
import secrets
import smtplib
import socket
import threading
import time
import traceback
import uuid
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta
from email.message import EmailMessage
from email.utils import formataddr
from pathlib import Path
from zoneinfo import ZoneInfo

import pandas as pd
import requests
import streamlit as st

try:
    from slack_sdk import WebClient
    from slack_sdk.errors import SlackApiError
    from slack_sdk.http_retry.builtin_handlers import RateLimitErrorRetryHandler
    _SLACK_SDK = True
except ImportError:
    _SLACK_SDK = False

# ═══════════════════════════════════════════════════════════════════════════
# CONSTANTS
# ═══════════════════════════════════════════════════════════════════════════

APP_DIR = Path(__file__).resolve().parent
DATA_DIR = Path(os.environ.get("PORTAL_DATA_DIR", APP_DIR / "data"))
OLD_CONFIG_FILE = APP_DIR / "portal_config.json"      # file used by the previous version
CREDENTIALS_FILE = DATA_DIR / "credentials.json"
LOGO = APP_DIR / "All Blue.png"
ON_STREAMLIT_CLOUD = os.path.exists("/mount/src")

TZ = ZoneInfo("Asia/Kolkata")
GRAPH_API = "https://graph.facebook.com/v25.0"
DEFAULT_ADMIN_EMAIL = "snigdha.arora@cars24.com"

SAVE_SECONDS = 10             # during a send, history is saved this often (GitHub allows about 500 saves an hour)
ROWS_PER_SAVE = 500
RETRY_WAITS = [15, 30, 60, 120, 300, 300, 300, 300, 300]     # seconds; about 30 minutes in total
DAILY_LIMIT_WAIT = 1800       # Gmail daily limit reached: try again every 30 minutes

KEEP_DAYS = 3                 # how long this browser stays signed in and an unsent message is remembered
MAX_ROWS = 500                # most rows shown in one table

SENT, FAILED, SKIPPED = "Sent", "Failed", "Skipped"
CHANNELS = {"slack": "💬 Slack", "email": "📧 Email", "whatsapp": "📱 WhatsApp"}

# table name -> (key column, columns)
TABLES: dict[str, tuple[str | None, list[str]]] = {
    "categories": ("id", ["id", "icon", "name", "type", "template", "updated_at", "updated_by"]),
    "settings": ("key", ["key", "value"]),
    "admins": ("email", ["email", "name", "role", "added"]),
    "history": (None, ["sent_at", "batch_id", "category", "channel", "name", "recipient", "status",
                       "detail", "subject", "attachment", "sent_by", "message"]),
}

DEFAULT_CATEGORIES = [
    {
        "id": "high_regularization",
        "name": "High Regularization Reasons",
        "icon": "🔴",
        "type": "template",
        "template": (
            "Hi {employee_name},\n\n"
            "Basis the recent audit, we observed that you have done attendance "
            "regularizations for more than 50% of the times in the month of {month_name}.\n\n"
            "Request you to please share the reason/background for the same so that we can "
            "close the audit observation from our end.\n\nThanks."
        ),
    },
    {
        "id": "missing_profile",
        "name": "Missing Profile Details",
        "icon": "📋",
        "type": "template",
        "template": (
            "Hi {employee_name},\n\n"
            "We observed that {pi_type} is currently missing/incomplete in your "
            "employee records.\n\n"
            "Request you to please share/update the required information at the earliest "
            "so that we can keep your records updated and complete the verification "
            "from our end.\n\nThanks!"
        ),
    },
    {"id": "policy_updates", "name": "Policy Updates", "icon": "📢", "type": "custom", "template": ""},
]

DEFAULT_SETTINGS = {
    "smtpFromName": "HR Team",
    "smtpFromEmail": "",
    "smtpHost": "smtp.gmail.com",
    "smtpPort": "587",
    "orgName": "Cars24",
    "emailSignature": "Thanks,\nHR Team",
    "hrSlackEmail": DEFAULT_ADMIN_EMAIL,
    "countryCode": "91",
}

# credential -> name in Streamlit secrets / environment
CREDENTIALS = {
    "slackToken": "SLACK_TOKEN",
    "waToken": "WA_TOKEN",
    "waPhoneId": "WA_PHONE_ID",
    "smtpPassword": "SMTP_PASSWORD",
}

COLUMN_ALIASES: dict[str, list[str]] = {
    "employee_name": ["employee_name", "employee name", "name", "full name", "emp name", "employee", "emp_name"],
    "email": ["email", "email address", "e-mail", "mail", "email id", "emailid", "official email", "work email"],
    "phone": ["phone", "mobile", "whatsapp", "contact", "phone number", "mobile number", "phonenumber", "mobilenumber"],
    "month_name": ["month", "month_name", "month name"],
    "pi_type": ["pi_type", "pi type", "info type", "missing info", "document type", "infotype", "documenttype"],
}


def now() -> datetime:
    return datetime.now(TZ)


def stamp() -> str:
    return now().strftime("%Y-%m-%d %H:%M:%S")


# ═══════════════════════════════════════════════════════════════════════════
# STORAGE
# Every write changes only its own row, so two people using the app at the same
# time cannot wipe out each other's categories.
# ═══════════════════════════════════════════════════════════════════════════

class LocalStore:
    """Files in the data/ folder. Permanent on a normal computer or server only."""

    kind = "local"
    label = "This computer"
    resumable = True
    settle = 5     # seconds to watch for another running copy before picking up an unfinished send

    def __init__(self, folder: Path):
        self.folder = folder
        self.lock = threading.RLock()
        folder.mkdir(parents=True, exist_ok=True)

    def _path(self, table: str) -> Path:
        return self.folder / f"{table}.jsonl"

    def read(self, table: str) -> list[dict]:
        with self.lock:
            path = self._path(table)
            if not path.exists():
                return []
            with open(path, encoding="utf-8") as fh:
                return [json.loads(line) for line in fh if line.strip()]

    def _rewrite(self, table: str, rows: list[dict]) -> None:
        # Write to a temp file first so a crash cannot leave a half-written file.
        tmp = self._path(table).with_suffix(".tmp")
        with open(tmp, "w", encoding="utf-8") as fh:
            fh.writelines(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)
        os.replace(tmp, self._path(table))

    def upsert(self, table: str, rows: list[dict]) -> None:
        key = TABLES[table][0]
        with self.lock:
            merged = {r[key]: r for r in self.read(table)}
            for r in rows:
                merged[r[key]] = {**merged.get(r[key], {}), **r}
            self._rewrite(table, list(merged.values()))

    def delete(self, table: str, key_value: str) -> None:
        key = TABLES[table][0]
        with self.lock:
            self._rewrite(table, [r for r in self.read(table) if r[key] != key_value])

    def append(self, table: str, rows: list[dict]) -> None:
        with self.lock, open(self._path(table), "a", encoding="utf-8") as fh:
            fh.writelines(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)


    # An unfinished send is kept here so it can carry on after a restart.
    def save_plan(self, job_id: str, data: bytes) -> None:
        folder = self.folder / "queue"
        folder.mkdir(exist_ok=True)
        tmp = folder / f"{job_id}.tmp"
        tmp.write_bytes(data)
        os.replace(tmp, folder / f"{job_id}.gz")

    def load_plans(self) -> dict[str, bytes]:
        return {f.stem: f.read_bytes() for f in sorted((self.folder / "queue").glob("*.gz"))}

    def drop_plan(self, job_id: str) -> None:
        (self.folder / "queue" / f"{job_id}.gz").unlink(missing_ok=True)

    def batch_rows(self, job_id: str) -> list[dict]:
        return [r for r in self.read("history") if r["batch_id"] == job_id]


class SheetStore:
    """A Google Sheet with one tab each for Categories, Settings, Admins and History."""

    kind = "sheet"
    label = "Google Sheet"
    resumable = False
    settle = 0

    def __init__(self, service_account: dict, sheet_url: str):
        import gspread

        self.gspread = gspread
        self.lock = threading.RLock()
        client = gspread.service_account_from_dict(service_account)
        opener = client.open_by_url if sheet_url.startswith("http") else client.open_by_key
        self.book = self._retry(opener, sheet_url)
        self.url = self.book.url
        existing = {ws.title: ws for ws in self._retry(self.book.worksheets)}
        self.tabs = {}
        for table, (_, cols) in TABLES.items():
            title = table.title()
            ws = existing.get(title)
            if ws is None:
                ws = self._retry(self.book.add_worksheet, title=title, rows=1000, cols=len(cols))
            header = self._retry(ws.row_values, 1)
            missing = [c for c in cols if c not in header]
            if missing:
                header = header + missing
                if ws.col_count < len(header):
                    self._retry(ws.resize, cols=len(header))
                self._retry(ws.update, [header], "A1", value_input_option="RAW")
            self.tabs[table] = ws

    def _retry(self, fn, *args, **kwargs):
        """Google allows about 60 requests a minute. Wait and try again when over that."""
        for wait in (2, 5, 15, 30, None):
            try:
                return fn(*args, **kwargs)
            except self.gspread.exceptions.APIError as exc:
                if wait is None or exc.response.status_code not in (429, 503):
                    raise
                time.sleep(wait)

    def _grid(self, table: str) -> tuple[list[str], list[list[str]]]:
        values = self._retry(self.tabs[table].get_all_values)
        return values[0], values[1:]

    def read(self, table: str) -> list[dict]:
        with self.lock:
            header, rows = self._grid(table)
        return [dict(zip(header, r)) for r in rows if any(r)]

    @staticmethod
    def _as_row(header: list[str], rec: dict) -> list[str]:
        return [str(rec.get(h, "")) for h in header]

    def upsert(self, table: str, rows: list[dict]) -> None:
        key = TABLES[table][0]
        ws = self.tabs[table]
        with self.lock:
            header, grid = self._grid(table)
            pos = header.index(key)
            line_of = {r[pos]: i for i, r in enumerate(grid, start=2)}
            updates, new = [], []
            for rec in rows:
                line = line_of.get(rec[key])
                if line:
                    old = dict(zip(header, grid[line - 2]))
                    updates.append({"range": f"A{line}", "values": [self._as_row(header, {**old, **rec})]})
                else:
                    new.append(self._as_row(header, rec))
            # RAW = keep text exactly as typed (no formulas, no reformatted phone numbers)
            if updates:
                self._retry(ws.batch_update, updates, value_input_option="RAW")
            if new:
                self._retry(ws.append_rows, new, value_input_option="RAW", table_range="A1")

    def delete(self, table: str, key_value: str) -> None:
        with self.lock:
            header, grid = self._grid(table)
            pos = header.index(TABLES[table][0])
            for line in reversed([i for i, r in enumerate(grid, start=2) if r[pos] == key_value]):
                self._retry(self.tabs[table].delete_rows, line)

    def append(self, table: str, rows: list[dict]) -> None:
        ws = self.tabs[table]
        with self.lock:
            header = self._retry(ws.row_values, 1)
            self._retry(ws.append_rows, [self._as_row(header, r) for r in rows],
                        value_input_option="RAW", table_range="A1")


class GitHubStore:
    """Files in a private GitHub repo. History is split into small files so saving stays fast.

    A copy is kept in memory, so only changed files are downloaded.
    """

    kind = "github"
    label = "GitHub"
    resumable = True
    settle = 75

    def __init__(self, repo: str, token: str):
        repo = re.sub(r"^https?://github\.com/|\.git$|/$", "", repo.strip())
        self.api = f"https://api.github.com/repos/{repo}"
        self.url = f"https://github.com/{repo}"
        self.headers = {"Authorization": f"Bearer {token.strip()}", "X-GitHub-Api-Version": "2022-11-28",
                        "Accept": "application/vnd.github+json"}
        self.lock = threading.RLock()
        self.files: dict[str, tuple[str, str]] = {}     # path -> (sha, text)
        self.plans: dict[str, str] = {}                 # path -> sha of unfinished sends
        self.last_write = 0.0
        info = self._call("GET", "")
        if info.status_code == 401:
            raise RuntimeError("GitHub did not accept the token. It may be wrong or expired.")
        if info.status_code == 404:
            raise RuntimeError(f"GitHub cannot find '{repo}', or the token has no access to it.")
        self._check(info)
        if not info.json().get("private"):
            raise RuntimeError(f"'{repo}' is public. Employee data must not go there. "
                               "Make the repo private, then try again.")
        self._refresh()

    def _call(self, method: str, path: str, **kwargs) -> requests.Response:
        for wait in (2, 5, 15, 60, None):
            try:
                resp = requests.request(method, self.api + path, headers=self.headers, timeout=30, **kwargs)
            except requests.RequestException:     # no connection, or no answer in time
                if wait is None:
                    raise
            else:
                busy = resp.status_code in (429, 500, 502, 503) or (
                    resp.status_code == 403 and "rate limit" in resp.text.lower())
                if not busy or wait is None:
                    return resp
            time.sleep(wait)
        raise AssertionError("unreachable")

    @staticmethod
    def _check(resp: requests.Response) -> None:
        if not resp.ok:
            try:
                reason = resp.json().get("message", "")
            except ValueError:
                reason = resp.text[:200]
            hint = " The token needs Contents: Read and write." if resp.status_code == 403 else ""
            raise RuntimeError(f"GitHub error {resp.status_code}: {reason}.{hint}")

    def _refresh(self) -> None:
        resp = self._call("GET", "/git/trees/HEAD", params={"recursive": "1"})
        if resp.status_code in (404, 409):      # brand new repo with nothing in it
            self.files, self.plans = {}, {}
            return
        self._check(resp)
        blobs = {f["path"]: f["sha"] for f in resp.json()["tree"] if f["type"] == "blob"}
        self.plans = {p: sha for p, sha in blobs.items() if p.startswith("queue/")}
        shas = {p: sha for p, sha in blobs.items() if p.endswith(".jsonl")}
        stale = [p for p, sha in shas.items() if self.files.get(p, ("",))[0] != sha]

        def download(path: str) -> tuple[str, tuple[str, str]]:
            return path, (shas[path], self._blob(shas[path]).decode("utf-8"))

        with ThreadPoolExecutor(8) as pool:
            fresh = dict(pool.map(download, stale))
        self.files = {p: fresh.get(p) or self.files[p] for p in shas}

    def _blob(self, sha: str) -> bytes:
        resp = self._call("GET", f"/git/blobs/{sha}")
        self._check(resp)
        return base64.b64decode(resp.json()["content"])

    @staticmethod
    def _parse(text: str) -> list[dict]:
        return [json.loads(line) for line in text.split("\n") if line.strip()]

    @staticmethod
    def _dump(rows: list[dict]) -> str:
        return "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)

    def _save(self, path: str, change) -> None:
        """Apply change(old text) -> new text. If someone else saved first, reload and apply it again."""
        with self.lock:
            for attempt in range(5):
                sha, text = self.files.get(path, ("", ""))
                new = change(text)
                if new == text:
                    return
                body = {"message": f"Update {path}",
                        "content": base64.b64encode(new.encode("utf-8")).decode("ascii")}
                if sha:
                    body["sha"] = sha
                resp = self._call("PUT", f"/contents/{path}", json=body)
                if resp.status_code in (409, 422) and attempt < 4:
                    time.sleep(1 + attempt)
                    self._refresh()
                    continue
                self._check(resp)
                self.files[path] = (resp.json()["content"]["sha"], new)
                self.last_write = time.time()
                return

    def read(self, table: str) -> list[dict]:
        # If a send is saving right now, use the copy in memory instead of waiting for it.
        if self.lock.acquire(blocking=False):
            try:
                # GitHub can show the old version for a few seconds after a save, so trust our copy then.
                if time.time() - self.last_write > 30:
                    self._refresh()
            except (requests.RequestException, RuntimeError) as exc:
                print(f"GitHub refresh failed, using the copy in memory: {exc}")
            finally:
                self.lock.release()
        files = dict(self.files)
        if table == "history":
            paths = sorted(p for p in files if p.startswith("history/"))
        else:
            paths = [p for p in (f"{table}.jsonl",) if p in files]
        return [row for p in paths for row in self._parse(files[p][1])]

    def upsert(self, table: str, rows: list[dict]) -> None:
        key = TABLES[table][0]

        def change(text: str) -> str:
            merged = {r[key]: r for r in self._parse(text)}
            for r in rows:
                merged[r[key]] = {**merged.get(r[key], {}), **r}
            return self._dump(list(merged.values()))
        self._save(f"{table}.jsonl", change)

    def delete(self, table: str, key_value: str) -> None:
        key = TABLES[table][0]
        self._save(f"{table}.jsonl",
                   lambda text: self._dump([r for r in self._parse(text) if r[key] != key_value]))

    def append(self, table: str, rows: list[dict]) -> None:
        lines = [self._dump([r]) for r in rows]

        def change(text: str) -> str:
            # If an earlier save went through but its reply was lost, its rows are already at the end.
            for k in range(len(lines), 0, -1):
                if text.endswith("".join(lines[:k])):
                    return text + "".join(lines[k:])
            return text + "".join(lines)

        with self.lock:
            prefix = f"{table}/{rows[0]['batch_id']}-"
            part = max(1, sum(p.startswith(prefix) for p in self.files))
            current = self.files.get(f"{prefix}{part:03d}.jsonl", ("", ""))[1]
            if current and current.count("\n") + len(rows) > ROWS_PER_SAVE:
                part += 1
            self._save(f"{prefix}{part:03d}.jsonl", change)

    def save_plan(self, job_id: str, data: bytes) -> None:
        path = f"queue/{job_id}.gz"
        with self.lock:
            for attempt in range(5):
                resp = self._call("PUT", f"/contents/{path}", json={
                    "message": f"Start {job_id}", "content": base64.b64encode(data).decode("ascii")})
                if resp.status_code in (409, 422) and attempt < 4:
                    time.sleep(1 + attempt)
                    self._refresh()
                    if path in self.plans:      # it did get saved, only the reply was lost
                        return
                    continue
                self._check(resp)
                self.plans[path] = resp.json()["content"]["sha"]
                return

    def load_plans(self) -> dict[str, bytes]:
        with self.lock:
            self._refresh()
            return {Path(p).stem: self._blob(sha) for p, sha in sorted(self.plans.items())}

    def drop_plan(self, job_id: str) -> None:
        path = f"queue/{job_id}.gz"
        with self.lock:
            for attempt in range(5):
                if path not in self.plans:
                    return
                resp = self._call("DELETE", f"/contents/{path}",
                                  json={"message": f"Finish {job_id}", "sha": self.plans[path]})
                if resp.status_code in (404, 409, 422) and attempt < 4:
                    time.sleep(1 + attempt)
                    self._refresh()
                    continue
                self._check(resp)
                self.plans.pop(path, None)
                return

    def batch_rows(self, job_id: str) -> list[dict]:
        with self.lock:
            self._refresh()
            files = dict(self.files)
        return [row for p in sorted(files) if p.startswith(f"history/{job_id}") for row in self._parse(files[p][1])]


def get_secret(key: str, fallback=""):
    """Streamlit secrets first, then environment variables."""
    try:
        if key in st.secrets:
            return st.secrets[key]
    except Exception:
        pass  # no secrets file at all
    return os.environ.get(key, fallback)


def seed(store) -> None:
    """First run only: load the defaults, or carry over the old portal_config.json."""
    if any(r["key"] == "_seeded" for r in store.read("settings")):
        return
    old: dict = {}
    if OLD_CONFIG_FILE.exists():
        old = json.loads(OLD_CONFIG_FILE.read_text(encoding="utf-8"))
    old_settings = old.get("settings", {})

    cats = old.get("categories") or DEFAULT_CATEGORIES
    store.upsert("categories", [{
        "id": c["id"], "icon": c.get("icon", "📄"), "name": c["name"], "type": c.get("type", "template"),
        "template": c.get("template", ""), "updated_at": stamp(), "updated_by": "",
    } for c in cats])
    admins = old.get("admins") or [{"name": "Snigdha Arora", "email": DEFAULT_ADMIN_EMAIL, "role": "admin"}]
    store.upsert("admins", [{
        "email": a["email"].lower(), "name": a["name"], "role": a.get("role", "admin"),
        "added": a.get("added", stamp()[:10]),
    } for a in admins])
    old_creds = {k: old_settings[k] for k in CREDENTIALS if old_settings.get(k)}
    if old_creds and not CREDENTIALS_FILE.exists():
        save_credentials(old_creds)
    store.upsert("settings", [
        {"key": k, "value": str(old_settings.get(k, v))} for k, v in DEFAULT_SETTINGS.items()
    ] + [{"key": "_seeded", "value": stamp()}])


@st.cache_resource(show_spinner="Opening saved data…")
def get_store():
    url = get_secret("GSHEET_URL")
    account = get_secret("gcp_service_account", None)
    repo, token = str(get_secret("GITHUB_DATA_REPO")), str(get_secret("GITHUB_DATA_TOKEN"))
    if repo and token:
        store = GitHubStore(repo, token)
    elif repo or token:
        raise RuntimeError("Only half of the GitHub setup is in Secrets. "
                           "Both GITHUB_DATA_REPO and GITHUB_DATA_TOKEN are needed.")
    elif url and account:
        store = SheetStore(dict(account), str(url).strip())
    elif url or account:
        raise RuntimeError("Only half of the Google Sheet setup is in Secrets. "
                           "Both GSHEET_URL and [gcp_service_account] are needed.")
    else:
        store = LocalStore(DATA_DIR)
    seed(store)
    return store


@st.cache_data(ttl=60, show_spinner=False)
def read_table(table: str) -> list[dict]:
    return get_store().read(table)


@st.cache_resource(ttl=60, max_entries=1, show_spinner=False)
def history_frame() -> pd.DataFrame:
    """All history. One shared copy to save memory, so never change it in place."""
    return pd.DataFrame(get_store().read("history"), columns=TABLES["history"][1])


def upsert(table: str, *rows: dict) -> None:
    get_store().upsert(table, list(rows))
    read_table.clear(table)


def delete(table: str, key_value: str) -> None:
    get_store().delete(table, key_value)
    read_table.clear(table)


def get_settings() -> dict:
    saved = {r["key"]: r["value"] for r in read_table("settings")}
    return {**DEFAULT_SETTINGS, **saved, **get_credentials()}


def save_settings(**values) -> None:
    upsert("settings", *[{"key": k, "value": str(v)} for k, v in values.items()])


def _local_credentials() -> dict:
    if CREDENTIALS_FILE.exists():
        return json.loads(CREDENTIALS_FILE.read_text(encoding="utf-8"))
    return {}


def get_credentials() -> dict:
    local = _local_credentials()
    return {k: str(get_secret(env) or local.get(k, "")).strip() for k, env in CREDENTIALS.items()}


def save_credentials(values: dict) -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    merged = {**_local_credentials(), **values}
    CREDENTIALS_FILE.write_text(json.dumps(merged, indent=2), encoding="utf-8")
    try:
        os.chmod(CREDENTIALS_FILE, 0o600)
    except OSError:
        pass


# ═══════════════════════════════════════════════════════════════════════════
# SENDING
# ═══════════════════════════════════════════════════════════════════════════

class SendError(Exception):
    """fatal: every other message on this channel would fail too.
    retry: a passing problem (no internet, too many requests). Nothing was sent, so it is safe to try again.
    daily_limit: the mail account has used up its quota for now."""

    def __init__(self, message: str, fatal: bool = False, retry: bool = False, daily_limit: bool = False):
        super().__init__(message)
        self.fatal, self.retry, self.daily_limit = fatal, retry or daily_limit, daily_limit


class Sender:
    """Reuses one Slack client and one email login for the whole batch."""

    SLACK_FATAL = {"invalid_auth", "not_authed", "account_inactive", "token_revoked", "token_expired",
                   "missing_scope"}
    WA_FATAL = {190, 10, 200}   # expired token, missing permission
    WA_BUSY = {4, 80007, 130429, 131048, 131056}

    def __init__(self, settings: dict, attachment: tuple[str, bytes] | None = None):
        self.s = settings
        self.attachment = attachment
        self._slack = None
        self._slack_ids: dict[str, str] = {}     # email -> Slack user id
        self._smtp: smtplib.SMTP | None = None

    def send(self, channel: str, recipient: str, message: str, subject: str = "") -> None:
        if channel == "email":
            self._send_email(recipient, subject, message)
        else:
            getattr(self, f"_send_{channel}")(recipient, message)

    def close(self) -> None:
        if self._smtp:
            try:
                self._smtp.quit()
            except Exception:
                pass
            self._smtp = None

    def _slack_client(self) -> WebClient:
        if not _SLACK_SDK:
            raise SendError("slack-sdk is not installed", fatal=True)
        if not self.s.get("slackToken"):
            raise SendError("Slack token not configured", fatal=True)
        if self._slack is None:
            # Waits and retries when Slack says "too many requests"
            self._slack = WebClient(token=self.s["slackToken"], timeout=30)
            self._slack.retry_handlers.append(RateLimitErrorRetryHandler(max_retry_count=5))
        return self._slack

    def load_slack_people(self) -> None:
        """For big sends: get everyone's Slack id in one go. Asking one by one is limited to about 50 a minute."""
        try:
            for page in self._slack_client().users_list(limit=200):
                for u in page["members"]:
                    email = (u.get("profile") or {}).get("email")
                    if email and not u.get("deleted"):
                        self._slack_ids[email.lower()] = u["id"]
        except Exception as exc:      # not essential: anyone missing is looked up one by one
            print(f"Could not load the full Slack list: {type(exc).__name__}: {exc}", flush=True)

    def _send_slack(self, email: str, message: str) -> None:
        client = self._slack_client()
        posting = False
        try:
            user_id = self._slack_ids.get(email.lower())
            if not user_id:
                user_id = client.users_lookupByEmail(email=email)["user"]["id"]
            if self.attachment:
                channel_id = client.conversations_open(users=user_id)["channel"]["id"]
                posting = True
                client.files_upload_v2(channel=channel_id, filename=self.attachment[0],
                                       file=io.BytesIO(self.attachment[1]), initial_comment=message)
                return
            try:
                posting = True
                client.chat_postMessage(channel=user_id, text=message)     # Slack opens the DM by itself
            except SlackApiError as exc:
                if exc.response.get("error") != "channel_not_found":
                    raise
                channel_id = client.conversations_open(users=user_id)["channel"]["id"]
                client.chat_postMessage(channel=channel_id, text=message)
        except SlackApiError as exc:
            err = exc.response.get("error", str(exc))
            friendly = {"users_not_found": "No Slack account with this email",
                        "ratelimited": "Slack asked us to slow down"}.get(err, err)
            raise SendError(friendly, fatal=err in self.SLACK_FATAL,
                            retry=err in ("ratelimited", "service_unavailable")) from exc
        except OSError as exc:        # network trouble
            reason = getattr(exc, "reason", exc)
            never_left = isinstance(reason, (ConnectionRefusedError, socket.gaierror))
            if posting and not never_left:
                raise SendError("No answer from Slack. It may or may not have arrived") from exc
            raise SendError("Cannot reach Slack", retry=True) from exc

    def _login_smtp(self) -> smtplib.SMTP:
        srv = smtplib.SMTP(self.s["smtpHost"], int(self.s["smtpPort"]), timeout=20)
        try:
            srv.starttls()
            srv.login(self.s["smtpFromEmail"], self.s["smtpPassword"])
        except Exception:
            srv.close()
            raise
        return srv

    def _send_email(self, to: str, subject: str, body: str) -> None:
        if not self.s.get("smtpFromEmail") or not self.s.get("smtpPassword"):
            raise SendError("Email login not configured", fatal=True)
        signature = self.s.get("emailSignature", "").strip()
        msg = EmailMessage()
        msg["Subject"] = " ".join(subject.split())
        msg["From"] = formataddr((self.s.get("smtpFromName", ""), self.s["smtpFromEmail"]))
        msg["To"] = to
        msg.set_content(f"{body}\n\n{signature}" if signature else body)
        if self.attachment:
            msg.add_attachment(self.attachment[1], maintype="application", subtype="octet-stream",
                               filename=self.attachment[0])
        try:
            if self._smtp is not None:
                try:                       # mail servers drop long connections; check first
                    alive = self._smtp.noop()[0] == 250
                except (smtplib.SMTPException, OSError):
                    alive = False
                if not alive:
                    self.close()
            if self._smtp is None:
                self._smtp = self._login_smtp()
        except smtplib.SMTPAuthenticationError as exc:
            if exc.smtp_code < 500:
                raise SendError("The mail server asked us to slow down", retry=True) from exc
            raise SendError("Email login failed. Check the address and app password", fatal=True) from exc
        except (smtplib.SMTPException, OSError) as exc:
            raise SendError("Cannot reach the mail server", retry=True) from exc
        try:
            self._smtp.send_message(msg)
        except smtplib.SMTPServerDisconnected as exc:
            self.close()
            raise SendError("Mail server disconnected. It may or may not have arrived") from exc
        except (smtplib.SMTPResponseException, smtplib.SMTPRecipientsRefused) as exc:
            self.close()
            if isinstance(exc, smtplib.SMTPRecipientsRefused):
                code, text = next(iter(exc.recipients.values()))
            else:
                code, text = exc.smtp_code, exc.smtp_error
            text = text.decode("utf-8", "replace") if isinstance(text, bytes) else str(text)
            if "5.4.5" in text or "sending limit" in text.lower():
                raise SendError("Gmail's daily sending limit is reached", daily_limit=True) from exc
            raise SendError(f"{code} {text}", retry=400 <= code < 500) from exc

    def _send_whatsapp(self, phone: str, message: str) -> None:
        if not self.s.get("waToken") or not self.s.get("waPhoneId"):
            raise SendError("WhatsApp credentials not configured", fatal=True)
        try:
            resp = requests.post(
                f"{GRAPH_API}/{self.s['waPhoneId']}/messages",
                headers={"Authorization": f"Bearer {self.s['waToken']}"},
                json={"messaging_product": "whatsapp", "to": phone, "type": "text", "text": {"body": message}},
                timeout=20,
            )
        except requests.ConnectionError as exc:
            if "aborted" in str(exc).lower():
                raise SendError("No answer from WhatsApp. It may or may not have arrived") from exc
            raise SendError("Cannot reach WhatsApp", retry=True) from exc
        data = resp.json()
        if resp.ok and data.get("messages"):
            return
        err = data.get("error", {})
        raise SendError(err.get("message", str(data)), fatal=err.get("code") in self.WA_FATAL,
                        retry=resp.status_code == 429 or err.get("code") in self.WA_BUSY)


def dedupe_key(channel, recipient, message, subject, attachment) -> tuple:
    return (channel, str(recipient).lower(), str(message).strip(),
            str(subject) if channel == "email" else "",
            "" if channel == "whatsapp" else str(attachment))


class SendJob:
    """One send. It lives on the server, so it does not depend on any browser tab."""

    WAITING, SENDING, DONE, STOPPED, ERROR = "waiting", "sending", "done", "stopped", "error"

    def __init__(self, category: str, sent_by: str, total: int, job_id: str = ""):
        self.id = job_id or now().strftime("%Y%m%d-%H%M%S-") + uuid.uuid4().hex[:4]
        self.category, self.sent_by, self.total = category, sent_by, total
        self.state = self.WAITING
        self.resumed = bool(job_id)
        self.results: list[dict] = []          # short rows, without the message, to save memory
        self.counts = {SENT: 0, FAILED: 0, SKIPPED: 0}
        self.unsaved: list[dict] = []          # full rows not in history yet
        self.save_lock = threading.Lock()
        self.saves = 0                         # goes up each time history is saved
        self.note = ""                         # what it is waiting for, if anything
        self.error = ""
        self.history_error = ""
        self.started = self.finished = 0.0
        self.done_before = 0                   # results that came from before a restart
        self.stop = threading.Event()

    @property
    def active(self) -> bool:
        return self.state in (self.WAITING, self.SENDING)

    @property
    def tally(self) -> str:
        return ", ".join(f"{self.counts[k]:,} {k.lower()}" for k in (SENT, FAILED, SKIPPED))

    def add(self, row: dict) -> None:
        self.results.append({k: row[k] for k in ("name", "channel", "recipient", "status", "detail", "sent_at")})
        self.counts[row["status"]] += 1

    def save_history(self, store) -> bool:
        """Save what is waiting. Returns True when nothing is left."""
        with self.save_lock:
            rows = self.unsaved[:ROWS_PER_SAVE]
            if rows:
                try:
                    store.append("history", rows)
                    del self.unsaved[:len(rows)]
                    self.saves += 1
                    self.history_error = ""
                except Exception as exc:       # the rows stay in the list for the next try
                    self.history_error = f"{type(exc).__name__}: {exc}"
            return not self.unsaved


def journal_file(job_id: str) -> Path:
    """Each result is also written here at once, so a crash loses at most the message being sent."""
    return DATA_DIR / "journal" / f"{job_id}.jsonl"


def read_journal(job_id: str) -> list[dict]:
    rows = []
    if journal_file(job_id).exists():
        for line in journal_file(job_id).read_text(encoding="utf-8").split("\n"):
            try:
                rows.append(json.loads(line))
            except ValueError:
                break          # empty last line, or one cut off by a crash
    return rows


class SendManager:
    """Runs sends in the background, one at a time. Extra ones wait for their turn.

    Every send is written to storage before it starts and removed when it ends. If the app
    restarts in between, resume_all() picks it up from the last message.
    """

    HOST = "cloud" if ON_STREAMLIT_CLOUD else "local"

    def __init__(self):
        self.turn = threading.Lock()
        self.jobs: list[SendJob] = []
        self.checking = False      # looking for sends that a restart interrupted

    @property
    def busy(self) -> bool:
        return self.checking or any(j.active for j in self.jobs)

    def _launch(self, job: SendJob, *args) -> None:
        self.jobs = [j for j in self.jobs if j.active] + [j for j in self.jobs if not j.active][-4:] + [job]
        self.jobs.sort(key=lambda j: j.id)
        threading.Thread(target=self._run, args=(job, *args), daemon=True, name=f"send-{job.id}").start()

    def start(self, items: list[dict], category: str, sent_by: str, settings: dict, store,
              attachment: tuple[str, bytes] | None, skip_repeats: bool) -> SendJob:
        # Email last: it is the slowest and has a daily limit.
        order = {"slack": 0, "whatsapp": 1, "email": 2}
        items = sorted(({k: i.get(k, "") for k in ("name", "channel", "recipient", "message", "subject", "skip")}
                        for i in items), key=lambda i: order[i["channel"]])
        job = SendJob(category, sent_by, len(items))
        self._launch(job, items, settings, store, attachment, skip_repeats)
        return job

    # ── carry on after a restart ───────────────────────────────────────────
    def resume_all(self, settings: dict, store) -> None:
        if store.resumable:
            self.checking = True
            threading.Thread(target=self._resume_all, args=(settings, store), daemon=True).start()

    def _resume_all(self, settings: dict, store) -> None:
        try:
            self._find_unfinished(settings, store)
        finally:
            self.checking = False

    def _find_unfinished(self, settings: dict, store) -> None:
        plans = {}
        for _ in range(20):
            try:
                plans = store.load_plans()
                break
            except Exception as exc:
                print(f"Could not check for unfinished sends, trying again: {exc}", flush=True)
                time.sleep(30)
        running = {t.name for t in threading.enumerate()} | {f"send-{j.id}" for j in self.jobs}
        for job_id, data in plans.items():
            if f"send-{job_id}" in running:
                continue
            try:
                plan = json.loads(gzip.decompress(data))
                if plan["host"] != self.HOST:      # belongs to the other copy (Codespaces or live app)
                    continue
                att = plan["attachment"]
                job = SendJob(plan["category"], plan["sent_by"], len(plan["items"]), job_id)
                self._launch(job, plan["items"], settings, store,
                             (att[0], base64.b64decode(att[1])) if att else None, plan["skip_repeats"])
            except Exception:
                traceback.print_exc()

    def _save_plan(self, job, items, store, attachment, skip_repeats) -> None:
        plan = {"host": self.HOST, "category": job.category, "sent_by": job.sent_by,
                "skip_repeats": skip_repeats, "items": items,
                "attachment": [attachment[0], base64.b64encode(attachment[1]).decode()] if attachment else None}
        try:
            store.save_plan(job.id, gzip.compress(json.dumps(plan, ensure_ascii=False).encode("utf-8")))
        except Exception as exc:
            print(f"Could not store the send for later: {exc}", flush=True)

    def _load_progress(self, job: SendJob, store) -> None:
        """Find out how far the send got before the restart."""
        job.note = "The app restarted. Checking where this send had reached."
        saved = store.batch_rows(job.id)
        while not job.stop.wait(store.settle):     # make sure no other copy is still sending it
            again = store.batch_rows(job.id)
            if len(again) == len(saved):
                break
            saved = again
        journal = read_journal(job.id)
        for row in saved + journal[len(saved):]:
            job.add(row)
        job.unsaved = journal[len(saved):]
        job.done_before = len(job.results)
        job.note = ""

    # ── the background thread. No st.* calls in here ───────────────────────
    def _run(self, job: SendJob, items, settings, store, attachment, skip_repeats) -> None:
        over = threading.Event()
        threading.Thread(target=self._housekeeping, args=(job, store, over), daemon=True).start()
        ready = not job.resumed
        if ready and store.resumable:
            self._save_plan(job, items, store, attachment, skip_repeats)
        with self.turn:
            job.started = time.time()
            for attempt in range(20):
                try:
                    if not ready:
                        job.results.clear()
                        job.counts = dict.fromkeys(job.counts, 0)
                        self._load_progress(job, store)
                        ready = True
                    if not job.stop.is_set():
                        job.state = job.SENDING
                        send_all(job, items, settings, store, attachment, skip_repeats, self.turn)
                    job.error = ""
                    break
                except Exception as exc:
                    traceback.print_exc()
                    job.error = f"{type(exc).__name__}: {exc}"
                    job.note = f"Hit a problem, trying again in 30 seconds. ({job.error})"
                    job.stop.wait(30)
        job.note = "Saving the last results to History."
        all_saved = False
        for wait in (2, 5, 15, 30, 60, 60, 60, 60):
            while job.unsaved and job.save_history(store) is False and not job.history_error:
                pass
            all_saved = not job.unsaved
            if all_saved:
                break
            time.sleep(wait)
        over.set()
        job.note = ""
        complete = len(job.results) >= job.total
        job.finished = time.time()
        job.state = job.DONE if complete else job.STOPPED if job.stop.is_set() else job.ERROR
        if all_saved and store.resumable and job.state != job.ERROR:
            try:
                store.drop_plan(job.id)
                journal_file(job.id).unlink(missing_ok=True)
            except Exception as exc:
                print(f"Could not clean up after the send: {exc}", flush=True)
        self._log(job)
        self._tell_sender(job, settings)

    @staticmethod
    def _log(job: SendJob) -> None:
        # Shows in the terminal or app logs. In Codespaces this output also keeps the machine awake.
        print(f"[{stamp()}] {job.category}: {len(job.results)} of {job.total} ({job.tally}) "
              f"{job.state} {job.note}", flush=True)

    def _housekeeping(self, job: SendJob, store, over: threading.Event) -> None:
        """Save history on the side, so a slow save never holds up the sending."""
        logged = 0.0
        while not over.wait(SAVE_SECONDS):
            job.save_history(store)
            if time.time() - logged > 60:
                logged = time.time()
                self._log(job)

    @staticmethod
    def _tell_sender(job: SendJob, settings: dict) -> None:
        """Slack the person who started a big send, so they do not have to keep checking."""
        if job.total < 50 or not job.sent_by or not settings.get("slackToken") or job.stop.is_set():
            return
        how = "finished" if job.state == job.DONE else "could not finish"
        try:
            Sender(settings).send("slack", job.sent_by, f"Your send \"{job.category}\" {how}: {job.tally}. "
                                  "Details are in History in the People & Culture app.")
        except Exception as exc:
            print(f"Could not tell the sender: {exc}", flush=True)


def send_all(job: SendJob, items: list[dict], settings: dict, store, attachment: tuple[str, bytes] | None,
             skip_repeats: bool, turn: threading.Lock) -> None:
    """Send everything from where the job stands now.

    item = {name, channel, recipient, message, subject, skip}
    """
    att_name = attachment[0] if attachment else ""

    def already_sent() -> set[tuple]:
        if not skip_repeats:
            return set()
        rows = store.read("history") + job.unsaved
        return {dedupe_key(h["channel"], h["recipient"], h["message"], h["subject"], h["attachment"])
                for h in rows if h["status"] == SENT}

    seen = already_sent()
    sender = Sender(settings, attachment)
    todo = items[len(job.results):]
    if sum(i["channel"] == "slack" and not i["skip"] for i in todo) > 100:
        job.note = "Getting the Slack user list. This takes a minute or two."
        sender.load_slack_people()
        job.note = ""
    dead: dict[str, str] = {}      # channel -> error that makes the rest pointless
    journal_file(job.id).parent.mkdir(parents=True, exist_ok=True)

    def attempt(item: dict, key: tuple) -> tuple[str, str] | None:
        """Send one message, waiting out passing problems. None = the person pressed Stop."""
        nonlocal seen
        waits = iter(RETRY_WAITS)
        while True:
            if job.stop.is_set():
                return None
            if skip_repeats and key in seen:
                return SKIPPED, "Already received this exact message"
            try:
                sender.send(item["channel"], item["recipient"], item["message"], item["subject"])
                return SENT, ""
            except SendError as exc:
                if exc.daily_limit:
                    job.note = f"Paused: {exc}. It will carry on by itself when Gmail allows more."
                    turn.release()             # let other sends go ahead meanwhile
                    try:
                        job.stop.wait(DAILY_LIMIT_WAIT)
                    finally:
                        turn.acquire()
                    seen |= already_sent()
                    job.note = ""
                    continue
                wait = next(waits, None) if exc.retry else None
                if wait is None:
                    if exc.fatal:
                        dead[item["channel"]] = str(exc)
                    return FAILED, str(exc)
                job.note = f"Paused: {exc}. Trying again in {wait} seconds."
                job.stop.wait(wait)
                job.note = ""
            except Exception as exc:
                return FAILED, f"{type(exc).__name__}: {exc}"

    try:
        with open(journal_file(job.id), "a", encoding="utf-8") as journal:
            for item in todo:
                if job.stop.is_set():
                    break
                ch, to = item["channel"], item["recipient"]
                key = dedupe_key(ch, to, item["message"], item["subject"], att_name)
                if item["skip"]:
                    outcome = SKIPPED, item["skip"]
                elif ch in dead:
                    outcome = FAILED, dead[ch]
                else:
                    outcome = attempt(item, key)
                    if outcome is None:
                        break
                status, detail = outcome
                if status == SENT:
                    seen.add(key)
                row = {
                    "sent_at": stamp(), "batch_id": job.id, "category": job.category, "channel": ch,
                    "name": item["name"], "recipient": to, "status": status, "detail": detail[:500],
                    "subject": item["subject"] if ch == "email" else "",
                    "attachment": "" if ch == "whatsapp" else att_name,
                    "sent_by": job.sent_by, "message": item["message"],
                }
                try:
                    journal.write(json.dumps(row, ensure_ascii=False) + "\n")
                    journal.flush()
                except OSError as exc:         # disk full: history still gets it
                    print(f"Journal: {exc}", flush=True)
                job.unsaved.append(row)
                job.add(row)
    finally:
        sender.close()


@st.cache_resource(show_spinner=False)
def get_manager() -> SendManager:
    manager = SendManager()
    manager.resume_all(get_settings(), get_store())
    return manager


def start_send(items: list[dict], category: str, attachment: tuple[str, bytes] | None,
               skip_repeats: bool) -> None:
    get_manager().start(items, category, current_user(), get_settings(), get_store(), attachment, skip_repeats)


# ═══════════════════════════════════════════════════════════════════════════
# HELPERS
# ═══════════════════════════════════════════════════════════════════════════

def extract_variables(template: str) -> list[str]:
    return list(dict.fromkeys(re.findall(r"\{(\w+)\}", template)))


def bad_placeholders(template: str) -> list[str]:
    """Things like {employee name} that look like a variable but would be sent as typed."""
    return [m for m in re.findall(r"\{[^{}]*\}", template) if not re.fullmatch(r"\{\w+\}", m)]


def render_message(template: str, values: dict) -> str:
    return re.sub(r"\{(\w+)\}", lambda m: str(values.get(m.group(1), m.group(0))), template)


def auto_detect_column(cols: list[str], field: str) -> str | None:
    lower = {c.lower().strip(): c for c in cols}
    for alias in COLUMN_ALIASES.get(field, []) + [field, field.replace("_", " ")]:
        if alias.lower() in lower:
            return lower[alias.lower()]
    return None


def read_employee_file(name: str, data: bytes) -> pd.DataFrame:
    """Read everything as text so phone numbers and employee codes stay as they are."""
    opts = {"dtype": str, "keep_default_na": False}
    if name.lower().endswith(".csv"):
        try:
            df = pd.read_csv(io.BytesIO(data), encoding="utf-8-sig", **opts)
        except UnicodeDecodeError:
            df = pd.read_csv(io.BytesIO(data), encoding="cp1252", **opts)
    else:
        df = pd.read_excel(io.BytesIO(data), **opts)
    df.columns = [str(c).strip() for c in df.columns]
    df = df.fillna("").astype(str)
    for i in range(df.shape[1]):
        df.isetitem(i, df.iloc[:, i].str.strip().str.replace(r" 00:00:00$", "", regex=True))
    return df[(df != "").any(axis=1)].reset_index(drop=True)


def clean_phone(raw: str, country_code: str) -> str:
    digits = re.sub(r"\D", "", re.sub(r"\.0$", "", raw.strip()))
    digits = digits.lstrip("0")
    return country_code + digits if len(digits) == 10 else digits


def contact_for(channel: str, email: str, phone: str, country_code: str) -> tuple[str, str]:
    """Return (recipient, reason to skip)."""
    if channel == "whatsapp":
        number = clean_phone(phone, country_code)
        if not number:
            return "", "No phone number"
        return number, "" if 11 <= len(number) <= 15 else "Phone number looks wrong"
    if not email:
        return "", "No email"
    return email, "" if re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email) else "Email looks wrong"


def cat_label(c: dict) -> str:
    return f"{c['icon']} {c['name']}"


def flash(message: str) -> None:
    """Show a message after the page refreshes."""
    st.session_state["flash"] = message


def current_user() -> str:
    return st.session_state.get("user_email", "")


def keep(key: str, default) -> str:
    """Give a widget a starting value and remember it when the person switches pages."""
    st.session_state.setdefault(key, default)
    return key


def kept_upload(label: str, slot: str, types: list[str]) -> dict | None:
    """A file uploader that remembers its file when the person switches pages."""
    saved = st.session_state.get(f"file_{slot}")
    if saved:
        c1, c2 = st.columns([4, 1], vertical_alignment="center")
        c1.markdown(f"📄 **{saved['name']}** ({len(saved['data']) / 1024:.1f} KB)")
        if c2.button("Remove", key=f"remove_{slot}", width="stretch"):
            del st.session_state[f"file_{slot}"]
            save_draft()
            st.rerun()
        return saved
    up = st.file_uploader(label, type=types, key=f"upload_{slot}")
    if up:
        st.session_state[f"file_{slot}"] = {"name": up.name, "data": up.getvalue(), "id": uuid.uuid4().hex[:8]}
        save_draft()
        st.rerun()
    return None


def time_left(job: SendJob) -> str:
    done = len(job.results) - job.done_before
    if done < 20 or job.note:
        return ""
    mins = (time.time() - job.started) / done * (job.total - len(job.results)) / 60
    return f" About {mins / 60:.1f} hours left." if mins > 90 else f" About {max(1, round(mins))} min left."


def show_job(job: SendJob) -> None:
    done = len(job.results)
    left = job.total - done
    with st.container(border=True):
        c1, c2 = st.columns([5, 1], vertical_alignment="center")
        if job.active:
            if job.state == job.WAITING and not job.note:
                c1.markdown(f"⏳ **{job.category}** is waiting for the send before it to finish.")
            else:
                c1.markdown(f"🚀 **Sending {job.category}:** {done:,} of {job.total:,}")
            if job.stop.is_set():
                c2.caption("Stopping…")
            elif c2.button("⏹️ Stop", key=f"stop_{job.id}", width="stretch"):
                job.stop.set()
                st.rerun(scope="fragment")
            st.progress(min(1.0, done / job.total), text=f"{job.tally}.{time_left(job)}")
            if job.note:
                st.warning(job.note, icon="⏸️")
            if job.resumed:
                st.caption("The app restarted during this send, so it picked up from where it had reached.")
            st.caption("This runs on its own. You can switch pages or close this tab.")
        else:
            if job.state == job.DONE:
                (c1.warning if job.counts[FAILED] else c1.success)(f"**{job.category}** finished: {job.tally}.")
            elif job.state == job.STOPPED:
                c1.warning(f"**{job.category}** was stopped with the Stop button: {job.tally}, {left:,} not "
                           "attempted. Send the same list again to reach the rest.")
            else:
                c1.error(f"**{job.category}** could not finish: {job.tally}, {left:,} not attempted. {job.error}")
            if c2.button("Hide", key=f"hide_{job.id}", width="stretch"):
                st.session_state.setdefault("hidden_jobs", set()).add(job.id)
                st.rerun(scope="fragment")
        if job.history_error:
            st.error("Some results are not saved to History yet. "
                     + ("Trying again. " if job.active else "Download them below. ") + job.history_error)
        if done and st.toggle("Show each person", key=f"show_{job.id}"):
            st.dataframe(pd.DataFrame(job.results[:-201:-1]), width="stretch", hide_index=True, height=280)
            if done > 200:
                st.caption("Showing the latest 200. The full list is in History.")
            if not job.active:
                st.download_button(
                    "⬇️ Download results", lambda: pd.DataFrame(job.results).to_csv(index=False).encode("utf-8-sig"),
                    f"send_results_{job.id}.csv", "text/csv", key=f"dl_{job.id}")


def show_sends() -> None:
    """Live status of sends, at the top of every page. Refreshes itself every 2 seconds."""
    manager = get_manager()
    was_active = manager.busy

    def panel() -> None:
        jobs = list(manager.jobs)
        if was_active and not manager.busy:
            st.rerun()          # finished: refresh the page once and stop polling
        hidden = st.session_state.get("hidden_jobs", set())
        for job in reversed(jobs):
            if job.active or (job.id not in hidden and time.time() - job.finished < 12 * 3600):
                show_job(job)

    st.fragment(panel, run_every=2 if was_active else None)()


# ═══════════════════════════════════════════════════════════════════════════
# PAGE: SEND MESSAGES
# ═══════════════════════════════════════════════════════════════════════════

def page_send() -> None:
    settings = get_settings()
    st.header("📤 Send Messages")

    cats = {c["id"]: c for c in read_table("categories")}
    if not cats:
        st.info("Add a category first, on the 📁 Categories page.")
        return

    col_cat, col_chan = st.columns([3, 2])
    with col_cat:
        st.subheader("Message Category")
        if st.session_state.get("draft_cat") not in cats:
            st.session_state["draft_cat"] = next(iter(cats))
        cat_id = st.selectbox("Select category", list(cats), key="draft_cat",
                              format_func=lambda i: cat_label(cats[i]))
        category = cats[cat_id]
        if category["type"] == "template" and category["template"]:
            st.markdown("**Template preview:**")
            st.code(category["template"], language=None, wrap_lines=True)
            template = category["template"]
        else:
            template = st.text_area(
                "Your message", height=180,
                key=keep(f"draft_custom_{cat_id}_{category['updated_at']}", category["template"]),
                placeholder="Hi {employee_name}, …",
                help="Any {column_name} in curly brackets is filled in for each person.",
            )

    with col_chan:
        st.subheader("Channels")
        channels = [c for c, on in {
            "slack": st.checkbox("💬 Slack", key=keep("draft_slack", True)),
            "email": st.checkbox("📧 Email", key=keep("draft_email", False)),
            "whatsapp": st.checkbox("📱 WhatsApp", key=keep("draft_whatsapp", False)),
        }.items() if on]
        if "slack" in channels and not settings["slackToken"]:
            st.warning("Slack token not set. Go to ⚙️ Settings.")
        if "email" in channels and not (settings["smtpFromEmail"] and settings["smtpPassword"]):
            st.warning("Email login not set. Go to ⚙️ Settings.")
        if "whatsapp" in channels:
            if not (settings["waToken"] and settings["waPhoneId"]):
                st.warning("WhatsApp credentials not set. Go to ⚙️ Settings.")
            st.caption("WhatsApp only delivers free text to people who messaged your number in the last "
                       "24 hours. Others need a Meta-approved template, which this app does not send yet. "
                       "**Sent** here means Meta accepted it, not that it was delivered.")

    if not channels:
        st.info("Select at least one channel above.")
        return
    if not template.strip():
        st.info("Write a message to continue.")
        return
    if bad_placeholders(template):
        st.error(f"Fix these first: {', '.join(bad_placeholders(template))}. "
                 "Variable names can only have letters, numbers and underscores, like {employee_name}.")
        return

    st.divider()
    st.subheader("Employee List")
    uploaded = kept_upload("Upload Excel or CSV file", "employees", ["xlsx", "xls", "csv"])
    if not uploaded:
        st.info("Upload an employee list to continue.")
        return
    try:
        if "df" not in uploaded:
            uploaded["df"] = read_employee_file(uploaded["name"], uploaded["data"])
        df = uploaded["df"]
    except Exception as exc:
        st.error(f"Could not read file: {exc}")
        return
    if df.empty:
        st.error("The uploaded file is empty.")
        return
    if df.columns.duplicated().any():
        st.error(f"Two columns have the same name: {', '.join(set(df.columns[df.columns.duplicated()]))}. "
                 "Rename one and upload again.")
        return
    st.success(f"Loaded {len(df)} rows, {len(df.columns)} columns")

    # ── Column mapping ─────────────────────────────────────────────────────
    st.subheader("Column Mapping")
    needed: list[str] = []
    if {"slack", "email"} & set(channels):
        needed.append("email")
    if "whatsapp" in channels:
        needed.append("phone")
    contact_fields = set(needed)
    variables = extract_variables(template)
    needed = list(dict.fromkeys(needed + variables))
    fields = needed if "employee_name" in needed else needed + ["employee_name"]

    NONE, SAME = "(not mapped)", "✏️ Same value for everyone"
    cols = list(df.columns)
    grid = st.columns(min(len(fields), 4))
    values: dict[str, pd.Series] = {}
    unmapped: list[str] = []
    for i, field in enumerate(fields):
        options = [NONE] + ([] if field in contact_fields else [SAME]) + cols
        auto = auto_detect_column(cols, field)
        with grid[i % len(grid)]:
            choice = st.selectbox(f"`{field}`" + ("" if field in needed else " (for history)"), options,
                                  key=keep(f"draft_map_{field}_{uploaded['id']}", auto or NONE))
            if choice == SAME:
                typed = st.text_input(f"Value for {field}", key=keep(f"draft_same_{field}", "")).strip()
                values[field] = pd.Series([typed] * len(df))
                if not typed:
                    unmapped.append(field)
            elif choice != NONE:
                values[field] = df[choice]
            elif field in needed:
                unmapped.append(field)
    if unmapped:
        st.warning(f"Still needed before sending: {', '.join(unmapped)}")
        return

    subject = ""
    if "email" in channels:
        subject = st.text_input(
            "Email subject", key=keep("draft_subject", f"HR Communication | {settings['orgName']}")).strip()
        if not subject:
            st.warning("Add an email subject.")
            return

    # ── Attachment ─────────────────────────────────────────────────────────
    st.subheader("📎 Attachment (optional)")
    att_file = kept_upload("Sent on Slack and Email only", "attachment", [
        "pdf", "png", "jpg", "jpeg", "gif", "doc", "docx", "xlsx", "xls", "csv", "txt", "ppt", "pptx"])
    attachment = (att_file["name"], att_file["data"]) if att_file else None
    if attachment and "slack" in channels:
        st.caption("Slack attachments need the `files:write` bot scope.")
    if attachment and "whatsapp" in channels:
        st.info("WhatsApp will get the text only, without the attachment.")

    # ── Build one job per person per channel ───────────────────────────────
    records = [{f: s.iloc[i] for f, s in values.items()} for i in range(len(df))]
    jobs: list[dict] = []
    for i, rec in enumerate(records):
        blank = [v for v in variables if not rec[v]]
        for ch in channels:
            to, problem = contact_for(ch, rec.get("email", ""), rec.get("phone", ""), settings["countryCode"])
            jobs.append({
                "name": rec.get("employee_name") or f"Row {i + 2}", "channel": ch, "recipient": to,
                "message": render_message(template, rec), "subject": subject,
                "skip": problem or (f"Blank in file: {', '.join(blank)}" if blank else ""),
            })

    st.subheader("Message Preview")
    for tab, rec in zip(st.tabs([f"Row {i + 2}" for i in range(min(3, len(df)))]), records):
        tab.text(render_message(template, rec))

    problems = [j for j in jobs if j["skip"]]
    if problems:
        with st.expander(f"⚠️ {len(problems)} will be skipped because of missing or wrong details", expanded=True):
            st.dataframe(pd.DataFrame(problems[:MAX_ROWS])[["name", "channel", "recipient", "skip"]],
                         width="stretch", hide_index=True)

    # ── Test ───────────────────────────────────────────────────────────────
    with st.expander("🧪 Send a test to yourself first"):
        test_email = st.text_input("Test email (Slack and Email)",
                                   value=current_user() or settings["hrSlackEmail"])
        test_phone = st.text_input("Test phone (WhatsApp)") if "whatsapp" in channels else ""
        if st.button("Send test"):
            sender = Sender(settings, attachment)
            for ch in channels:
                to, problem = contact_for(ch, test_email.strip(), test_phone, settings["countryCode"])
                try:
                    if problem:
                        raise SendError(problem)
                    sender.send(ch, to, jobs[0]["message"], f"[TEST] {subject}")
                    st.success(f"{CHANNELS[ch]}: test sent to {to}")
                except Exception as exc:
                    st.error(f"{CHANNELS[ch]}: {exc}")
            sender.close()

    # ── Send ───────────────────────────────────────────────────────────────
    st.divider()
    skip_repeats = st.checkbox(
        "Skip anyone who already received this exact message", key=keep("draft_skip", True),
        help="Uses History. If a send stops halfway, send the same list again and only the rest will go out.")
    count = len(jobs) - len(problems)
    # The tick belongs to this exact message, list and set of channels. Any change clears it.
    fingerprint = hashlib.md5(repr((
        st.session_state.get("send_no", 0), attachment and attachment[0],
        [(j["channel"], j["recipient"], j["message"], j["subject"]) for j in jobs])).encode()).hexdigest()
    emails = sum(j["channel"] == "email" and not j["skip"] for j in jobs)
    if emails > 1500:
        st.info(f"This has {emails:,} emails. Google Workspace allows about 2,000 a day from one account, so the "
                "app will pause at the limit and carry on by itself when Gmail allows more.")
    confirmed = st.checkbox(
        f"I have checked the preview. Send up to {count} messages on "
        f"{', '.join(CHANNELS[c] for c in channels)}.", key=f"confirm_{fingerprint}")
    if st.button("🚀 Send Messages", type="primary", width="stretch", disabled=not (confirmed and count)):
        start_send(jobs, category["name"], attachment, skip_repeats)
        st.session_state["send_no"] = st.session_state.get("send_no", 0) + 1
        flash("Send started. The status is at the top of the page.")
        st.rerun()


# ═══════════════════════════════════════════════════════════════════════════
# PAGE: HISTORY
# ═══════════════════════════════════════════════════════════════════════════

def page_history(can_send: bool) -> None:
    c1, c2 = st.columns([5, 1], vertical_alignment="center")
    c1.header("🕘 History")
    if c2.button("🔄 Refresh", width="stretch"):
        history_frame.clear()
    everything = df = history_frame()
    if df.empty:
        st.info("Nothing sent yet. Every message you send will be listed here.")
        return

    c1, c2, c3, c4 = st.columns([2, 2, 2, 3])
    period = c1.selectbox("Period", ["Last 7 days", "Last 30 days", "Last 90 days", "All time"], index=1)
    cat = c2.selectbox("Category", ["All"] + sorted(df["category"].unique()))
    status = c3.selectbox("Status", ["All", SENT, FAILED, SKIPPED])
    search = c4.text_input("Search by name, email or phone").strip().lower()

    if period != "All time":
        cutoff = (now() - timedelta(days=int(period.split()[1]))).strftime("%Y-%m-%d %H:%M:%S")
        df = df[df["sent_at"] >= cutoff]
    if cat != "All":
        df = df[df["category"] == cat]
    if status != "All":
        df = df[df["status"] == status]
    if search:
        df = df[(df["name"].astype(str) + " " + df["recipient"].astype(str)).str.lower()
                .str.contains(search, regex=False)]
    if df.empty:
        st.info("Nothing matches these filters.")
        return

    n = df["status"].value_counts()
    m = st.columns(4)
    m[0].metric("Sent", int(n.get(SENT, 0)))
    m[1].metric("Failed", int(n.get(FAILED, 0)))
    m[2].metric("Skipped", int(n.get(SKIPPED, 0)))
    m[3].metric("People reached", df.loc[df["status"] == SENT, "name"].nunique())

    tab_batches, tab_all = st.tabs(["Sends", "All messages"])
    with tab_batches:
        summary = (df.assign(**{s: df["status"].eq(s) for s in (SENT, FAILED, SKIPPED)})
                   .groupby("batch_id")
                   .agg(Date=("sent_at", "min"), Category=("category", "first"),
                        Channels=("channel", lambda s: ", ".join(sorted(set(s)))),
                        Sent=(SENT, "sum"), Failed=(FAILED, "sum"), Skipped=(SKIPPED, "sum"),
                        By=("sent_by", "first"))
                   .sort_index(ascending=False))
        st.dataframe(summary, width="stretch", hide_index=True)
        picked = st.selectbox("Open a send", list(summary.index), format_func=lambda b: (
            f"{summary.loc[b, 'Date'][:16]}  {summary.loc[b, 'Category']}  "
            f"({summary.loc[b, 'Sent']} sent, {summary.loc[b, 'Failed']} failed)"))
        batch = df[df["batch_id"] == picked]
        # Failed ones first, and not too many rows at once: big tables make the app run out of memory.
        batch = batch.sort_values("status", key=lambda c: c.map({FAILED: 0, SKIPPED: 1, SENT: 2}), kind="stable")
        st.dataframe(batch[["name", "channel", "recipient", "status", "detail", "message"]].head(MAX_ROWS),
                     width="stretch", hide_index=True)
        if len(batch) > MAX_ROWS:
            st.caption(f"Showing {MAX_ROWS} of {len(batch):,}. Use the filters above, or download the full list "
                       "from All messages.")

        failed = everything[(everything["batch_id"] == picked)
                            & (everything["status"] == FAILED)].to_dict("records")
        if failed and can_send:
            att_name = next((r["attachment"] for r in failed if r["attachment"]), "")
            attachment = None
            if att_name:
                again = st.file_uploader(f"This send had an attachment ({att_name}). Attach it again to retry.",
                                         key=f"retry_att_{picked}")
                attachment = (att_name, again.getvalue()) if again else None
            if st.button(f"🔁 Retry {len(failed)} failed", type="primary",
                         disabled=bool(att_name and not attachment)):
                start_send([{**r, "skip": ""} for r in failed], failed[0]["category"], attachment,
                           skip_repeats=True)
                st.rerun()

    with tab_all:
        view = df.iloc[::-1]
        st.dataframe(view.drop(columns=["batch_id"]).head(MAX_ROWS), width="stretch", hide_index=True)
        if len(view) > MAX_ROWS:
            st.caption(f"Showing the latest {MAX_ROWS} of {len(view):,}. The download has all of them.")
        st.download_button("⬇️ Download as CSV", lambda: view.to_csv(index=False).encode("utf-8-sig"),
                           f"message_history_{stamp()[:10]}.csv", "text/csv", width="stretch")


# ═══════════════════════════════════════════════════════════════════════════
# PAGE: CATEGORIES
# ═══════════════════════════════════════════════════════════════════════════

def save_category(cat_id: str, icon: str, name: str, kind: str, template: str) -> str:
    """Save one category. Returns an error message, or "" if it worked."""
    if not name.strip():
        return "Category name is required."
    if bad_placeholders(template):
        return (f"Fix these: {', '.join(bad_placeholders(template))}. Variable names can only have letters, "
                "numbers and underscores, like {employee_name}.")
    if kind == "template" and not template.strip():
        return "Add the template text, or choose the type 'custom' to write it at the time of sending."
    upsert("categories", {
        "id": cat_id, "icon": icon.strip() or "📄", "name": name.strip(), "type": kind,
        "template": template, "updated_at": stamp(), "updated_by": current_user(),
    })
    return ""


def page_categories() -> None:
    st.header("📁 Message Categories")
    type_help = "template: fixed text. custom: you write or edit the message each time you send."
    var_help = "Use {variable} for anything that changes per person, like {employee_name}."

    st.subheader("Existing Categories")
    for cat in read_table("categories"):
        # Keys use the category's own id and last-saved time, so a box can never show another category's text.
        k = f"{cat['id']}_{cat['updated_at']}"
        with st.expander(cat_label(cat)):
            c1, c2, c3 = st.columns([1, 3, 2])
            icon = c1.text_input("Icon", cat["icon"], key=f"icon_{k}")
            name = c2.text_input("Name", cat["name"], key=f"name_{k}")
            kind = c3.selectbox("Type", ["template", "custom"], index=int(cat["type"] == "custom"),
                                key=f"type_{k}", help=type_help)
            template = st.text_area("Template", cat["template"], height=200, key=f"template_{k}", help=var_help)
            found = extract_variables(template)
            if found:
                st.caption("Variables: " + ", ".join(f"`{{{v}}}`" for v in found))
            b1, b2 = st.columns(2)
            if b1.button("💾 Save", key=f"save_{k}", width="stretch"):
                error = save_category(cat["id"], icon, name, kind, template)
                if error:
                    st.error(error)
                else:
                    flash("Category saved.")
                    st.rerun()
            with b2.popover("🗑️ Delete", width="stretch"):
                st.write(f"Delete **{cat['name']}**? Its past messages stay in History.")
                if st.button("Yes, delete", key=f"del_{k}"):
                    delete("categories", cat["id"])
                    flash("Category deleted.")
                    st.rerun()

    st.divider()
    st.subheader("Add New Category")
    # The form empties only after a successful save, so an error does not lose the typed text.
    n = st.session_state.get("new_cat_no", 0)
    with st.form(f"add_category_{n}"):
        c1, c2, c3 = st.columns([1, 3, 2])
        icon = c1.text_input("Icon", "📄", key=f"new_icon_{n}")
        name = c2.text_input("Name", placeholder="e.g. Onboarding Welcome", key=f"new_name_{n}")
        kind = c3.selectbox("Type", ["template", "custom"], help=type_help, key=f"new_type_{n}")
        template = st.text_area("Template", height=160, help=var_help, key=f"new_template_{n}",
                                placeholder="Hi {employee_name},\n\nYour message here…")
        if st.form_submit_button("➕ Add Category", width="stretch"):
            taken = {c["name"].lower() for c in read_table("categories")}
            if name.strip().lower() in taken:
                error = f"There is already a category called '{name.strip()}'."
            else:
                error = save_category(uuid.uuid4().hex[:12], icon, name, kind, template)
            if error:
                st.error(error)
            else:
                st.session_state["new_cat_no"] = n + 1
                flash(f"Category '{name.strip()}' added.")
                st.rerun()


# ═══════════════════════════════════════════════════════════════════════════
# PAGE: SETTINGS
# ═══════════════════════════════════════════════════════════════════════════

def credential_input(label: str, key: str, placeholder: str) -> str | None:
    """Password box that never sends the saved value to the browser. Returns a new value or None."""
    if get_secret(CREDENTIALS[key]):
        st.text_input(label, value="Set in Streamlit Secrets", disabled=True, key=f"cred_{key}")
        return None
    saved = bool(_local_credentials().get(key))
    new = st.text_input(label, type="password", key=f"cred_{key}",
                        placeholder="Saved. Type here only to replace it." if saved else placeholder)
    if ON_STREAMLIT_CLOUD or get_store().kind != "local":
        st.caption(f"To keep this after a restart, add `{CREDENTIALS[key]}` in Streamlit Cloud → "
                   "App settings → Secrets.")
    return new.strip() or None


def page_settings() -> None:
    s = get_settings()
    st.header("⚙️ Settings")
    t_slack, t_email, t_wa, t_org, t_backup = st.tabs(
        ["💬 Slack", "📧 Email", "📱 WhatsApp", "🏢 Org Info", "💾 Storage & Backup"])

    with t_slack:
        token = credential_input("Bot User OAuth Token", "slackToken", "xoxb-...")
        hr_email = st.text_input("Default email for test messages", s["hrSlackEmail"])
        c1, c2 = st.columns(2)
        if c1.button("💾 Save Slack Settings", width="stretch"):
            if token:
                save_credentials({"slackToken": token})
            save_settings(hrSlackEmail=hr_email.strip())
            st.success("Slack settings saved.")
        if c2.button("🔌 Test Connection", width="stretch", key="slack_test"):
            if not (token or s["slackToken"]):
                st.error("Enter a Slack token first.")
            elif not _SLACK_SDK:
                st.error("slack-sdk is not installed. Check requirements.txt.")
            else:
                try:
                    r = WebClient(token=token or s["slackToken"]).auth_test()
                    st.success(f"Connected as **{r['user']}** on **{r['team']}**")
                except Exception as exc:
                    st.error(f"Connection failed: {exc}")
        st.caption("Bot scopes: `chat:write`, `users:read`, `users:read.email`, `im:write`, "
                   "`files:write` (for attachments)")

    with t_email:
        from_email = st.text_input("From Email", s["smtpFromEmail"], placeholder="hr@company.com").strip()
        from_name = st.text_input("From Name", s["smtpFromName"])
        c1, c2 = st.columns(2)
        host = c1.text_input("SMTP Host", s["smtpHost"]).strip()
        port = c2.number_input("SMTP Port", 1, 65535, int(s["smtpPort"]))
        password = credential_input("App Password", "smtpPassword", "Gmail app password")
        signature = st.text_area("Email Signature", s["emailSignature"], height=100)
        c1, c2 = st.columns(2)
        if c1.button("💾 Save Email Settings", width="stretch"):
            if password:
                save_credentials({"smtpPassword": password})
            save_settings(smtpFromEmail=from_email, smtpFromName=from_name.strip(), smtpHost=host,
                          smtpPort=int(port), emailSignature=signature)
            st.success("Email settings saved.")
        if c2.button("📨 Send Test Email", width="stretch"):
            sender = Sender({"smtpFromEmail": from_email, "smtpFromName": from_name, "smtpHost": host,
                             "smtpPort": port, "smtpPassword": password or s["smtpPassword"],
                             "emailSignature": signature})
            try:
                sender.send("email", from_email, "This is a test email from the People & Culture app.",
                            "Test email")
                st.success(f"Test email sent to {from_email}")
            except Exception as exc:
                st.error(str(exc))
            sender.close()
        st.caption("Gmail: turn on 2-Step Verification, then Google Account → Security → App passwords.")

    with t_wa:
        wa_token = credential_input("Access Token", "waToken", "EAA...")
        wa_id = credential_input("Phone Number ID", "waPhoneId", "1234567890")
        code = st.text_input("Country code added to 10-digit numbers", s["countryCode"])
        c1, c2 = st.columns(2)
        if c1.button("💾 Save WhatsApp Settings", width="stretch"):
            new = {k: v for k, v in {"waToken": wa_token, "waPhoneId": wa_id}.items() if v}
            if new:
                save_credentials(new)
            save_settings(countryCode=re.sub(r"\D", "", code))
            st.success("WhatsApp settings saved.")
        if c2.button("🔌 Test Connection", width="stretch", key="wa_test"):
            tok, pid = wa_token or s["waToken"], wa_id or s["waPhoneId"]
            if not (tok and pid):
                st.error("Enter the token and phone number ID first.")
            else:
                try:
                    d = requests.get(f"{GRAPH_API}/{pid}", headers={"Authorization": f"Bearer {tok}"},
                                     timeout=10).json()
                    if d.get("id"):
                        st.success(f"Connected. Number: {d.get('display_phone_number', d['id'])}")
                    else:
                        st.error(f"Failed: {d.get('error', {}).get('message', d)}")
                except Exception as exc:
                    st.error(f"Error: {exc}")

    with t_org:
        org = st.text_input("Organisation Name", s["orgName"])
        if st.button("💾 Save Org Info", width="stretch"):
            save_settings(orgName=org.strip())
            st.success("Org info saved.")

    with t_backup:
        store = get_store()
        if store.kind != "local":
            st.success(f"Saving to {store.label}. [Open it]({store.url})")
        else:
            st.info(f"Saving to the folder `{DATA_DIR}` on the machine running this app.")
        backup = {t: read_table(t) for t in ("categories", "admins")}
        backup["settings"] = [r for r in read_table("settings") if r["key"] != "_seeded"]
        st.download_button("⬇️ Download backup", json.dumps(backup, indent=2, ensure_ascii=False).encode(),
                           f"portal_backup_{stamp()[:10]}.json", "application/json", width="stretch")
        st.caption("Has categories, settings and admins. No tokens or passwords. "
                   "Download history from the 🕘 History page.")
        restore = st.file_uploader("Restore from a backup or an old portal_config.json", type=["json"])
        if restore and st.button("Restore", width="stretch"):
            try:
                data = json.loads(restore.getvalue().decode("utf-8"))
                cats = [{**{c: "" for c in TABLES["categories"][1]},
                         **{k: v for k, v in c.items() if k in TABLES["categories"][1]},
                         "id": c["id"], "name": c["name"], "icon": c.get("icon", "📄"),
                         "type": c.get("type", "template"), "updated_at": stamp()}
                        for c in data["categories"]]
                raw = data.get("settings", [])
                pairs = raw.items() if isinstance(raw, dict) else [(r["key"], r["value"]) for r in raw]
                new_settings = {k: v for k, v in pairs if k in DEFAULT_SETTINGS}
            except (ValueError, KeyError, TypeError, AttributeError) as exc:
                st.error(f"This does not look like a backup file ({type(exc).__name__}).")
            else:
                if cats:
                    upsert("categories", *cats)
                if new_settings:
                    save_settings(**new_settings)
                flash(f"Restored {len(cats)} categories and the settings. Admins were not changed.")
                st.rerun()


# ═══════════════════════════════════════════════════════════════════════════
# PAGE: ADMIN MANAGEMENT
# ═══════════════════════════════════════════════════════════════════════════

def page_admin() -> None:
    admins = read_table("admins")
    st.header("👥 Admin Management")
    if get_secret("APP_PASSCODE"):
        st.caption("Only these people can sign in. Viewers can only see History.")
    else:
        st.warning("This list is not enforced yet. Anyone who can open the app can use everything in it. "
                   "Add `APP_PASSCODE` to Secrets to turn on sign-in.")
    st.dataframe(pd.DataFrame(admins, columns=TABLES["admins"][1]), width="stretch", hide_index=True)

    if len(admins) > 1:
        st.subheader("Remove Admin")
        people = {a["email"]: a for a in admins[1:]}     # the first admin is protected
        email = st.selectbox("Select admin to remove", list(people),
                             format_func=lambda e: f"{people[e]['name']} ({e})")
        if st.button("🗑️ Remove Selected Admin", width="stretch"):
            delete("admins", email)
            flash(f"Removed {people[email]['name']}.")
            st.rerun()

    st.subheader("Add New Admin")
    with st.form("add_admin_form", clear_on_submit=True):
        c1, c2 = st.columns(2)
        name = c1.text_input("Full Name", placeholder="Jane Doe").strip()
        email = c2.text_input("Email", placeholder="jane.doe@cars24.com").strip().lower()
        role = st.selectbox("Role", ["admin", "viewer"])
        if st.form_submit_button("➕ Add Admin", width="stretch"):
            if not name or not email:
                st.error("Name and email are required.")
            elif any(a["email"] == email for a in admins):
                st.warning(f"{email} is already on the list.")
            else:
                upsert("admins", {"email": email, "name": name, "role": role, "added": stamp()[:10]})
                flash(f"{name} added.")
                st.rerun()


# ═══════════════════════════════════════════════════════════════════════════
# APP SHELL
# ═══════════════════════════════════════════════════════════════════════════

# A locked laptop or a sleeping tab loses its connection, and the browser comes back as a brand new
# visitor. Two cookies let the app recognise it again:
#   pc_browser  a random id, used to find the unsent message this browser was working on
#   pc_login    who signed in and until when, signed so that it cannot be faked

def browser_id() -> str:
    if "browser_id" not in st.session_state:
        found = str(st.context.cookies.get("pc_browser", ""))
        st.session_state["browser_id"] = found if re.fullmatch(r"[0-9a-f]{32}", found) else secrets.token_hex(16)
    return st.session_state["browser_id"]


@st.cache_data(show_spinner=False)
def login_key(passcode: str) -> bytes:
    return hashlib.pbkdf2_hmac("sha256", passcode.encode(), b"people-culture-login", 300_000)


def make_login(email: str, passcode: str) -> str:
    text = base64.urlsafe_b64encode(f"{int(time.time()) + KEEP_DAYS * 86400}|{email}".encode()).decode().rstrip("=")
    return f"{text}.{hmac.new(login_key(passcode), text.encode(), 'sha256').hexdigest()}"


def read_login(token: str, passcode: str) -> str:
    """Return the email inside a valid login cookie, or "". Changing the passcode cancels every login."""
    text, _, signature = token.partition(".")
    expected = hmac.new(login_key(passcode), text.encode(), "sha256").hexdigest()
    if not hmac.compare_digest(signature.encode(), expected.encode()):
        return ""
    until, _, email = base64.urlsafe_b64decode(text + "=" * (-len(text) % 4)).decode().partition("|")
    return email if int(until) > time.time() else ""


def send_cookies() -> None:
    """Every value here is made by this app (hex, base64 and dots), so it is safe inside the script."""
    age = KEEP_DAYS * 86400
    login = st.session_state.get("login_token", "")
    lines = [f'set("pc_browser", "{browser_id()}", {age});']
    if login:
        lines.append(f'set("pc_login", "{login}", {age});')
    elif st.session_state.get("signed_out"):
        lines.append('set("pc_login", "", 0);')
    st.html("<script>(() => { const set = (k, v, age) => { document.cookie = `${k}=${v}; path=/; max-age=${age}; "
            "SameSite=Lax` + (location.protocol === 'https:' ? '; Secure' : ''); };"
            + " ".join(lines) + " })();</script>", unsafe_allow_javascript=True)


def draft_path(part: str) -> Path:
    owner = hashlib.sha256(f"{browser_id()}|{st.session_state.get('login_email', '')}".encode()).hexdigest()[:40]
    return DATA_DIR / "drafts" / f"{owner}.{part}.json"


def save_draft() -> None:
    """Remember the page, choices and files of an unsent message. Writes only what changed."""
    ss = st.session_state
    parts: dict[str, object] = {"form": {k: v for k, v in ss.items()
                                         if str(k).startswith("draft_") and isinstance(v, (str, bool))}}
    if not ss.get("signed_in"):
        parts["form"]["user_email"] = current_user()
    for slot in ("employees", "attachment"):
        parts[slot] = ss.get(f"file_{slot}")
    written = ss.setdefault("written_parts", {})
    for part, value in parts.items():
        mark = (value or {}).get("id") if part != "form" else json.dumps(value, sort_keys=True)
        if part in written and written[part] == mark:
            continue
        path = draft_path(part)
        try:
            if value is None:
                path.unlink(missing_ok=True)
            else:
                if part != "form":
                    value = {"name": value["name"], "id": value["id"],
                             "data": base64.b64encode(value["data"]).decode()}
                path.parent.mkdir(parents=True, exist_ok=True)
                tmp = path.with_suffix(f".{uuid.uuid4().hex[:6]}.tmp")
                tmp.write_text(json.dumps(value), encoding="utf-8")
                os.replace(tmp, path)
            written[part] = mark
        except OSError as exc:
            print(f"Could not remember the unsent message: {exc}", flush=True)


def restore_draft() -> None:
    """Once per connection: bring back what this browser was working on."""
    ss = st.session_state
    if ss.get("draft_checked"):
        return
    ss["draft_checked"] = True
    folder = DATA_DIR / "drafts"
    if not folder.exists():
        return
    for old in folder.iterdir():
        try:
            if time.time() - old.stat().st_mtime > KEEP_DAYS * 86400:
                old.unlink()
        except OSError:
            pass
    written = ss.setdefault("written_parts", {})
    for part in ("form", "employees", "attachment"):
        try:
            value = json.loads(draft_path(part).read_text(encoding="utf-8"))
            if part == "form":
                for k, v in value.items():
                    ss[k] = v
            else:
                ss[f"file_{part}"] = {**value, "data": base64.b64decode(value["data"])}
                written[part] = value["id"]
                if part == "employees":
                    flash("Welcome back. Your list and message are still here.")
        except FileNotFoundError:
            pass
        except (OSError, ValueError, KeyError) as exc:
            print(f"Could not bring back the unsent message: {exc}", flush=True)


def sign_in() -> str:
    """Return the user's role. Stops the page until they are signed in (if a passcode is set)."""
    ss = st.session_state
    admins = {a["email"].lower(): a for a in read_table("admins")}
    passcode = str(get_secret("APP_PASSCODE"))
    if not passcode:
        return "admin"
    if not ss.get("signed_in") and not ss.get("signed_out"):
        token = str(st.context.cookies.get("pc_login", ""))
        email = read_login(token, passcode) if token else ""
        if email in admins:
            ss.update(signed_in=True, login_email=email, login_token=token)
    if ss.get("signed_in") and ss["login_email"] in admins:
        ss["user_email"] = ss["login_email"]
        return admins[ss["login_email"]]["role"]

    st.title("People & Culture")
    with st.form("sign_in"):
        email = st.text_input("Work email").strip().lower()
        typed = st.text_input("Passcode", type="password")
        st.caption(f"This browser stays signed in for {KEEP_DAYS} days. On a shared computer, sign out when done.")
        if st.form_submit_button("Sign in", type="primary"):
            if email in admins and hmac.compare_digest(typed.encode(), passcode.encode()):
                ss.pop("signed_out", None)
                ss.update(signed_in=True, login_email=email, login_token=make_login(email, passcode))
                st.rerun()
            time.sleep(1)     # slows down guessing
            st.error("Email or passcode is not right, or this email is not on the admin list.")
    send_cookies()
    st.stop()


def main() -> None:
    has_logo = LOGO.exists()
    st.set_page_config(page_title="People & Culture", page_icon=str(LOGO) if has_logo else "💙",
                       layout="wide", initial_sidebar_state="expanded")
    try:
        store = get_store()
    except Exception as exc:
        st.error("Could not open the saved data, so the app has stopped to avoid losing anything.")
        st.code(f"{type(exc).__name__}: {exc}", language=None)
        st.info("Check the storage lines in Streamlit Secrets against the steps in SETUP.md.")
        if st.button("Try again"):
            st.rerun()
        st.stop()

    get_manager()        # also picks up any send that a restart interrupted
    role = sign_in()
    restore_draft()
    if "flash" in st.session_state:
        st.toast(st.session_state.pop("flash"), icon="✅")

    with st.sidebar:
        if has_logo:
            st.image(str(LOGO), width=180)
        st.markdown("### :primary[People & Culture]")
        st.divider()
        pages = ["📤 Send Messages", "🕘 History", "📁 Categories", "⚙️ Settings", "👥 Admin Management"]
        allowed = pages if role == "admin" else ["🕘 History"]
        if st.session_state.get("draft_page") not in allowed:
            st.session_state["draft_page"] = allowed[0]
        page = st.radio("Navigation", allowed, key="draft_page", label_visibility="collapsed")
        st.divider()
        s = get_settings()
        dot = lambda ok: "🟢" if ok else "🔴"
        st.markdown(
            "**Channel Status**  \n"
            f"{dot(s['slackToken'])} Slack  \n"
            f"{dot(s['smtpFromEmail'] and s['smtpPassword'])} Email  \n"
            f"{dot(s['waToken'] and s['waPhoneId'])} WhatsApp")
        st.markdown("**Saving to**  \n" + (
            "🔴 Temporary storage" if ON_STREAMLIT_CLOUD and store.kind == "local" else f"🟢 {store.label}"))
        if st.session_state.get("signed_in"):
            st.caption(f"Signed in as {current_user()}")
            if st.button("Sign out"):
                st.session_state.clear()
                st.session_state["signed_out"] = True      # also removes the cookie, see send_cookies
                st.rerun()
        else:
            names = {a["email"]: a["name"] for a in read_table("admins")}
            if st.session_state.get("user_email") not in names:
                st.session_state["user_email"] = ""
            st.selectbox("Sending as (shown in History)", [""] + list(names), key="user_email",
                         format_func=lambda e: names.get(e, "Not selected"))

    if ON_STREAMLIT_CLOUD and store.kind == "local":
        st.error("**New categories and history will disappear when this app restarts.** Streamlit Cloud does not "
                 "keep files. Connect a private GitHub repo (steps in SETUP.md) to save them for good.")

    # Keep what was filled in on the Send page while another page is open.
    for key in list(st.session_state):
        if str(key).startswith("draft_") and key != "draft_page":
            st.session_state[key] = st.session_state[key]
    save_draft()
    send_cookies()

    # A running send saved more history: drop the cached copy so History shows it.
    saves = [(j.id, j.saves) for j in get_manager().jobs]
    if st.session_state.get("seen_saves") != saves:
        st.session_state["seen_saves"] = saves
        history_frame.clear()

    if role == "admin":
        show_sends()
    try:
        if page == pages[0]:
            page_send()
        elif page == pages[1]:
            page_history(can_send=role == "admin")
        elif page == pages[2]:
            page_categories()
        elif page == pages[3]:
            page_settings()
        else:
            page_admin()
    except Exception as exc:
        traceback.print_exc()      # full details go to the app logs
        where = traceback.extract_tb(exc.__traceback__)[-1]
        st.error("Something went wrong on this page. Any send that is running is not affected.")
        st.code(f"{type(exc).__name__}: {exc}\n{Path(where.filename).name}, line {where.lineno}", language=None)
        if st.button("Try again", key="page_retry"):
            read_table.clear()
            st.rerun()


if __name__ == "__main__":
    main()