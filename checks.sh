#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(readlink -f "$0")")"
python3 -m compileall -q -x 'attic|tools' .
export WARDEN_STATE="$(mktemp -d)"
trap 'rm -rf "$WARDEN_STATE"' EXIT
python3 - <<'PY'
import pathlib, sys, warden
shadow = sorted(p.stem for p in pathlib.Path(".").glob("*.py")
                if p.stem in sys.stdlib_module_names and p.stem != "warden")
assert not shadow, f"these shadow the stdlib: {shadow}"
cfg = warden.load_cfg()
assert set(cfg) == set(warden.DEFAULTS), set(cfg) ^ set(warden.DEFAULTS)
assert cfg["channels"] and all(c in warden.CH_ALL for c in cfg["channels"])
warden.save_cfg(dict(cfg, force=3, channels=[]))
c2 = warden.load_cfg()
assert c2["force"] == 3 and c2["channels"] == warden.CH_ALL
st = warden.Store(warden.Classifier(cfg))
e, deep = st.place("e4:aa:5d:3f:2a:11", 2, "", ip="192.168.1.9", src="wifi")
assert e and deep and e.src == "wifi" and e.tier in warden.TIER_ORDER
assert warden.cod_hex("1057032") == "102108"
print("checks OK -", e.tier, e.labels)
PY
