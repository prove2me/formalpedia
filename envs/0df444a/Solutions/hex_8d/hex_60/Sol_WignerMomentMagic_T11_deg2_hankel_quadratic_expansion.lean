-- Prove2me | solution 1 for WignerMomentMagic.T11_deg2_hankel_quadratic_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:54:41.397558+00:00
-- url     : https://prove2.me/submissions/6b4eb07c-898d-40fa-a22b-621d55c33a5e

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_9c.hex_c4.Thm_WignerMomentMagic_deg2_pointwise_expand

open WignerMomentMagic

theorem solution (v0 v1 v2 : Int) (xs : List Int) :
    sumXPolySq [v0, v1, v2] xs =
      v0 * v0 * sumPow 1 xs +
      2 * v0 * v1 * sumPow 2 xs +
      (v1 * v1 + 2 * v0 * v2) * sumPow 3 xs +
      2 * v1 * v2 * sumPow 4 xs +
      v2 * v2 * sumPow 5 xs := by
  induction xs with
  | nil => simp only [sumXPolySq, sumPow]; omega
  | cons x xs ih =>
    simp only [sumXPolySq, evalPoly, sumPow, ipowInt, Int.mul_zero, Int.add_zero, Int.mul_one]
    rw [ih, deg2_pointwise_expand v0 v1 v2 x, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
