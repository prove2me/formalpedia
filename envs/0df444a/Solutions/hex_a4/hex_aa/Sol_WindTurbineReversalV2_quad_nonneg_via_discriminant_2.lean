-- Prove2me | solution 2 for WindTurbineReversalV2.quad_nonneg_via_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:24:09.653638+00:00
-- url     : https://prove2.me/submissions/c8398393-3595-4f1a-8f5d-ad1bd9d81d70

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_ea.hex_47.Thm_WindTurbineReversalV2_sq_nonneg

open WindTurbineReversalV2

theorem solution (A B C v : Int) (hA : 0 < A) (hdisc : 0 ≤ 4 * A * C - B * B) :
    0 ≤ A * v * v + B * v + C := by
  have hsq : 0 ≤ (2 * A * v + B) * (2 * A * v + B) := sq_nonneg (2 * A * v + B)
  have hid : 4 * A * (A * v * v + B * v + C) =
      (2 * A * v + B) * (2 * A * v + B) + (4 * A * C - B * B) := by grind
  have h4A : 0 ≤ 4 * A * (A * v * v + B * v + C) := by omega
  by_cases h : 0 ≤ A * v * v + B * v + C
  · exact h
  · have hneg : 0 < -(A * v * v + B * v + C) := by omega
    have h4Ap : 0 < 4 * A := by omega
    have hprod : 0 < (4 * A) * (-(A * v * v + B * v + C)) := Int.mul_pos h4Ap hneg
    have hflip : (4 * A) * (-(A * v * v + B * v + C)) = -(4 * A * (A * v * v + B * v + C)) := by grind
    omega
