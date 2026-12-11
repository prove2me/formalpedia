-- Prove2me | solution 2 for WindTurbineReversalV2.iabs_mul_nonneg_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:05:48.562688+00:00
-- url     : https://prove2.me/submissions/736c3ce0-a281-4f0a-8e24-f09a5dc68970

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution {c x : Int} (hc : 0 ≤ c) :
    iabs (c * x) = c * iabs x := by
  by_cases hx : 0 ≤ x
  · have hcx : 0 ≤ c * x := Int.mul_nonneg hc hx
    simp [iabs, hx, hcx]
  · have hnx : 0 ≤ -x := by omega
    have hcnx : 0 ≤ c * (-x) := Int.mul_nonneg hc hnx
    have hcx_le : c * x ≤ 0 := by
      have : c * (-x) = -(c * x) := by grind
      omega
    by_cases h0 : c * x = 0
    · have : c * (-x) = 0 := by grind
      simp [iabs, hx, h0, this]
    · have hnot : ¬ (0 ≤ c * x) := by omega
      simp only [iabs, hx, hnot, ↓reduceIte]
      grind
