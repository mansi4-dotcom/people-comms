# Setup

## 1. Replace the files

In your GitHub repo, replace `app.py` and `requirements.txt`, and add `.streamlit/config.toml`.
Keep `All Blue.png` next to `app.py`.

Before you redeploy: if the live app still shows categories you want, copy their text somewhere first.
Redeploying wipes them.

If the app runs on your own computer, you can stop here. Everything is saved in the `data` folder.

## 2. Connect a private GitHub repo (needed on Streamlit Cloud)

1. On GitHub, click + → New repository. Name it `people-comms-data`, choose **Private**, and create it.
   Keep it separate from the repo that holds the code, or every save would restart the app.
2. Click your photo → Settings → Developer settings → Personal access tokens → Fine-grained tokens →
   Generate new token.
3. Fill in:
   - Name: `people comms app`
   - Expiration: the longest you are allowed. Put a reminder in your calendar to renew it.
   - Repository access: **Only select repositories** → `people-comms-data`
   - Permissions: add **Contents** and set it to **Read and write**
4. Generate it and copy the token. GitHub shows it only once.
5. In Streamlit Cloud, open your app → Settings → Secrets, and paste this with your own values:

```toml
GITHUB_DATA_REPO  = "your-github-name/people-comms-data"
GITHUB_DATA_TOKEN = "github_pat_..."

SLACK_TOKEN   = "xoxb-..."
SMTP_PASSWORD = "gmail app password"
WA_TOKEN      = "EAA..."
WA_PHONE_ID   = "1234567890"
APP_PASSCODE  = "a long passcode for your team"
```

Leave out any line you do not use.

6. Reboot the app. The sidebar should say **Saving to: 🟢 GitHub**. The app creates its files by itself.
   It refuses to start if the data repo is public.

## 3. Check it works

1. Add a test category.
2. In Streamlit Cloud, choose Reboot app.
3. Open the app again. The category should still be there.

## Good to know

- The data repo holds employee names, contact details and message text. Keep it private and check that
  Cars24 is fine with this data being on GitHub.
- Deleted text stays in the repo's past versions.
- If the app says GitHub did not accept the token, it has probably expired. Make a new one and update Secrets.
- `APP_PASSCODE` turns on sign-in. Only emails on the Admin Management page can sign in, and viewers see
  History only. Everyone shares one passcode, so change it when someone leaves the team.
- Never upload `portal_config.json`, the `data` folder or any token to GitHub. If an old
  `portal_config.json` with tokens is already there, create new tokens.

## Optional: use a Google Sheet instead

If you get Google Cloud access later, the app also accepts `GSHEET_URL` and a `[gcp_service_account]` block
in Secrets. Remove the two GITHUB_DATA lines when you switch. Data is not moved across by itself: use
Settings → Storage & Backup for categories, and download History first.
