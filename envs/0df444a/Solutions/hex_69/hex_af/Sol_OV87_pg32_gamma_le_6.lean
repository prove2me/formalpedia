-- Prove2me | solution 1 for OV87.pg32_gamma_le_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:30:28.663235+00:00
-- url     : https://prove2.me/submissions/5a5a0dc1-7c94-4b02-abdf-600b53116976

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    dominatesBip incMask incMask [0, 1, 2] [0, 1, 2] = true := by
  decide
