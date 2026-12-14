-- Prove2me | solution 3 for YmBhanotCreutz.all_8_confinement_strips_verified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:19.982079+00:00
-- url     : https://prove2.me/submissions/31faa6ec-cb90-4ae2-a6ed-3d1d95ea6f28

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    allStrips.all checkStrip = true := by
  first | rfl | decide
