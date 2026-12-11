-- Prove2me | solution 2 for SLkWildCore.v5_sl2_valid_and_wild
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:21:21.397776+00:00
-- url     : https://prove2.me/submissions/72b09c15-0efa-42ae-a3fb-ea17f8a4431d

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkV5 = true := by decide
