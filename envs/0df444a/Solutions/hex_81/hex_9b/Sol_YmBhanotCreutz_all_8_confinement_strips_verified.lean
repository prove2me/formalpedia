-- Prove2me | solution 1 for YmBhanotCreutz.all_8_confinement_strips_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:46:26.089154+00:00
-- url     : https://prove2.me/submissions/9c04f55a-f402-4840-8150-d3d1fed1de36

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem solution :
    allStrips.all checkStrip = true := by
  decide
