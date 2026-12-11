-- Prove2me | solution 1 for DenseClusteringDyadicV3.dyadic_norm_boost_iterated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:50:05.542022+00:00
-- url     : https://prove2.me/submissions/c9ba231d-18f4-4dc0-b4c1-25df3c50fb9b

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE
import Theorems.hex_21.hex_df.Thm_DenseClusteringDyadicV3_int_pow_nonneg

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution
    (a : Nat → Int)
    (hnonneg : ∀ m, 0 ≤ a m)
    (hstep : ∀ m, 1 ≤ m → a m * a m ≤ a 0 * a (2 * m)) :
    ∀ k : Nat, a 1 ^ (2 ^ k) ≤ a 0 ^ (2 ^ k - 1) * a (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    change a 1 ^ 1 ≤ a 0 ^ 0 * a 1
    grind
  | succ j ih =>
    have hpow_split : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      have : 2 ^ (j + 1) = 2 ^ j * 2 := rfl
      omega
    have h2pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hexp_sub : (2 ^ j - 1) + (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by omega
    have hLHS : a 1 ^ (2 ^ (j + 1)) = a 1 ^ (2 ^ j) * a 1 ^ (2 ^ j) := by
      rw [hpow_split, Int.pow_add]
    have hposL : 0 ≤ a 1 ^ (2 ^ j) := int_pow_nonneg (a 1) (hnonneg 1) (2 ^ j)
    have hposR : 0 ≤ a 0 ^ (2 ^ j - 1) * a (2 ^ j) :=
      Int.mul_nonneg (int_pow_nonneg (a 0) (hnonneg 0) (2 ^ j - 1)) (hnonneg (2 ^ j))
    have hsq : a 1 ^ (2 ^ j) * a 1 ^ (2 ^ j) ≤
        (a 0 ^ (2 ^ j - 1) * a (2 ^ j)) * (a 0 ^ (2 ^ j - 1) * a (2 ^ j)) :=
      Int.mul_le_mul ih ih hposL hposR
    have hstep_j : a (2 ^ j) * a (2 ^ j) ≤ a 0 * a (2 * 2 ^ j) := hstep (2 ^ j) h2pos
    have hpow_2j : 2 * 2 ^ j = 2 ^ (j + 1) := by
      have : 2 ^ (j + 1) = 2 ^ j * 2 := rfl
      omega
    rw [hpow_2j] at hstep_j
    have hA0sq : 0 ≤ a 0 ^ (2 ^ j - 1) * a 0 ^ (2 ^ j - 1) :=
      Int.mul_nonneg (int_pow_nonneg (a 0) (hnonneg 0) (2 ^ j - 1))
                     (int_pow_nonneg (a 0) (hnonneg 0) (2 ^ j - 1))
    have hmul_step : (a 0 ^ (2 ^ j - 1) * a 0 ^ (2 ^ j - 1)) * (a (2 ^ j) * a (2 ^ j)) ≤
        (a 0 ^ (2 ^ j - 1) * a 0 ^ (2 ^ j - 1)) * (a 0 * a (2 ^ (j + 1))) :=
      Int.mul_le_mul_of_nonneg_left hstep_j hA0sq
    have hrearr1 : (a 0 ^ (2 ^ j - 1) * a (2 ^ j)) * (a 0 ^ (2 ^ j - 1) * a (2 ^ j)) =
        (a 0 ^ (2 ^ j - 1) * a 0 ^ (2 ^ j - 1)) * (a (2 ^ j) * a (2 ^ j)) := by grind
    have hrearr2 : (a 0 ^ (2 ^ j - 1) * a 0 ^ (2 ^ j - 1)) * (a 0 * a (2 ^ (j + 1))) =
        (a 0 ^ (2 ^ j - 1) * a 0 ^ (2 ^ j - 1) * a 0) * a (2 ^ (j + 1)) := by grind
    have hpow_comb : a 0 ^ (2 ^ j - 1) * a 0 ^ (2 ^ j - 1) * a 0 = a 0 ^ (2 ^ (j + 1) - 1) := by
      rw [← Int.pow_add, ← Int.pow_succ]
      exact congrArg (a 0 ^ ·) hexp_sub
    rw [hLHS]
    rw [hrearr1] at hsq
    rw [hrearr2, hpow_comb] at hmul_step
    omega
