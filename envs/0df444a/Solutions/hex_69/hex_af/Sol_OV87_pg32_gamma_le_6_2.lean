-- Prove2me | solution 2 for OV87.pg32_gamma_le_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:48:43.272481+00:00
-- url     : https://prove2.me/submissions/e5874e82-32c9-40a6-96a8-d50a48612e09

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    dominatesBip incMask incMask [0, 1, 2] [0, 1, 2] = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
