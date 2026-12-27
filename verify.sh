#!/usr/bin/env bash
# Pass a mathlib checkout or an existing Lean project using the same commit.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?Pass a path to the pinned mathlib checkout or a project using it}"
lean --version | grep 'version 4.36.0'
lib=.
if [[ -d .lake/packages/mathlib ]]; then lib=.lake/packages/mathlib; fi
[[ "$(git -C "$lib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
git -C "$lib" diff --quiet HEAD -- Mathlib
printf 'mathlib %s\n' "$(git -C "$lib" rev-parse HEAD)"
libpath="$(lake env printenv LEAN_PATH)"
abs=()
IFS=: read -ra paths <<< "$libpath"
for d in "${paths[@]}"; do
  if [[ -n "$d" ]]; then abs+=("$(realpath -m "$d")"); fi
done
work="$(mktemp -d "${TMPDIR:-/tmp}/q-transport-XXXXXXXX")"
printf 'Fresh module directory %s\n' "$work"
export LEAN_PATH="$work:$(IFS=:; echo "${abs[*]}")"
export LEAN_NUM_THREADS=1
cd "$root"
for mod in ExteriorCount; do
  sha256sum "$mod.lean"
  lean -j1 -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean"
done
printf 'Clean elaboration complete.\n'
cd "$work"
for mod in ExteriorCount; do
  leanchecker -v "$mod"
done
printf 'ExteriorCount replayed by leanchecker.\n'
if [[ -n "${LEAN4LEAN_DIR:-}" ]]; then
  checker="$LEAN4LEAN_DIR"
  [[ "$checker" = /* && -x "$checker/.lake/build/bin/lean4lean" ]]
  [[ "$(git -C "$checker" rev-parse HEAD)" = d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436 ]]
  git -C "$checker" diff --quiet HEAD
  sha256sum "$checker/.lake/build/bin/lean4lean"
  for mod in ExteriorCount; do
    "$checker/.lake/build/bin/lean4lean" -v "$mod"
  done
  printf 'ExteriorCount replayed by Lean4Lean.\n'
fi
if [[ "${EXPORT:-0}" == 1 ]]; then
  pred=(Transport.partition_positive Transport.exterior_count Transport.exterior_bracket Transport.bracket_from_roots)
  printf 'Exporting %s\n' "${pred[*]}"
  leanexport ExteriorCount -- "${pred[@]}" > hh.ndjson
  wc -lc hh.ndjson
  sha256sum hh.ndjson
  head -n 1 hh.ndjson
  leanchecker --from-export hh.ndjson
  nanoda_bin --help | sed -n '1p'
  nanoda_bin "$root/nanoda.json"
  printf 'Full proof closure accepted by both checkers.\n'
fi
printf 'Outputs retained in %s\n' "$work"
