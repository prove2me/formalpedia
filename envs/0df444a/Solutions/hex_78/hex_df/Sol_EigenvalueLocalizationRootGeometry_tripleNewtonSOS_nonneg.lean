-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.tripleNewtonSOS_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:07:12.682843+00:00
-- url     : https://prove2.me/submissions/f698a1b3-b2c2-474e-9878-dbfc7f36c990

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (a b c : Int) : 0 ≤ tripleNewtonSOS a b c := by
  unfold tripleNewtonSOS
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := fun t => by
    rw [Int.pow_succ, Int.pow_one]; exact by cases Int.le_total 0 t with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (sq a) (sq _)) (Int.mul_nonneg (sq b) (sq _))) (Int.mul_nonneg (sq c) (sq _))
