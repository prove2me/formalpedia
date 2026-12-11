-- Prove2me | solution 1 for WindTurbineReversalV2.iabs_mul_nonneg_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:04:52.282705+00:00
-- url     : https://prove2.me/submissions/538e45b5-3295-46c5-a852-45a2b5c014ab

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution {c x : Int} (hc : 0 ≤ c) :
    iabs (c * x) = c * iabs x := by
  unfold iabs
  by_cases hx : 0 ≤ x
  · have : 0 ≤ c * x := Int.mul_nonneg hc hx
    simp [hx, this]
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · have hcp : 0 < c := by omega
      have hxn : x < 0 := by omega
      have : c * x < 0 := Int.mul_neg_of_pos_of_neg hcp hxn
      have h2 : ¬ (0 ≤ c * x) := by omega
      simp [hx, h2, Int.mul_neg]
