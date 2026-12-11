-- Prove2me | solution 1 for WindTurbineReversalV2.iabs_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:04:04.125981+00:00
-- url     : https://prove2.me/submissions/23de7f0a-39df-45ea-973a-3e8b35c65376

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (x : Int) : iabs x * iabs x = x * x := by
  unfold iabs
  split
  · rfl
  · exact Int.neg_mul_neg x x
