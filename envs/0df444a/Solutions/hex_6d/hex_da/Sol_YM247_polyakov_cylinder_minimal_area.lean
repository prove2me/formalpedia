-- Prove2me | solution 1 for YM247.polyakov_cylinder_minimal_area
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:19.480327+00:00
-- url     : https://prove2.me/submissions/81fd6dd6-8e70-4956-8784-9128c0ed894f

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (L R Lt : Nat) (hR : 2 * R ≤ L) :
    R * Lt ≤ (L - R) * Lt := by
  exact Nat.mul_le_mul_right Lt (by omega)
