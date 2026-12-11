-- Prove2me | solution 2 for CoadjointFlagSync.rigidity_uniqueness_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:30:26.373049+00:00
-- url     : https://prove2.me/submissions/917d0081-3ce9-472c-980c-ecf3370f02a6

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_19.hex_b1.Thm_CoadjointFlagSync_sq_nonneg

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 w12 w13 w23 : Int)
    (hD1 : 0 < D1) (hD2 : 0 < D2)
    (h12 : 0 ≤ -4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)))
    (h23 : 0 ≤ -4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13))) :
    w12 = w13 ∧ w13 = w23 := by
  have hP : 0 < D1 + D2 := by omega
  have hA : 0 < 4 * D2 * (D1 + D2) := Int.mul_pos (by omega) hP
  have hB : 0 < 4 * D1 * (D1 + D2) := Int.mul_pos (by omega) hP
  have hsq1 : (w13 - w23) * (w13 - w23) = 0 := by
    have hnn := sq_nonneg (w13 - w23)
    have hmul : 4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)) ≤ 0 := by
      have : -4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23))
          = -(4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23))) := by
        have n1 : -4 * D2 = -(4 * D2) := by omega
        rw [n1, Int.neg_mul, Int.neg_mul]
      omega
    have hge : 0 ≤ 4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)) :=
      Int.mul_nonneg (Int.le_of_lt hA) hnn
    have heq : 4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)) = 0 := by omega
    rcases Int.mul_eq_zero.mp heq with hzero | hzero
    · omega
    · exact hzero
  have hsq2 : (w12 - w13) * (w12 - w13) = 0 := by
    have hnn := sq_nonneg (w12 - w13)
    have hmul : 4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13)) ≤ 0 := by
      have : -4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13))
          = -(4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13))) := by
        have n1 : -4 * D1 = -(4 * D1) := by omega
        rw [n1, Int.neg_mul, Int.neg_mul]
      omega
    have hge : 0 ≤ 4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13)) :=
      Int.mul_nonneg (Int.le_of_lt hB) hnn
    have heq : 4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13)) = 0 := by omega
    rcases Int.mul_eq_zero.mp heq with hzero | hzero
    · omega
    · exact hzero
  have hz1 : w13 - w23 = 0 := by
    rcases Int.mul_eq_zero.mp hsq1 with h | h <;> exact h
  have hz2 : w12 - w13 = 0 := by
    rcases Int.mul_eq_zero.mp hsq2 with h | h <;> exact h
  exact ⟨by omega, by omega⟩
