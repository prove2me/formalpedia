-- Prove2me | solution 1 for DenseClusteringDyadicV3.int_pow_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:48:59.290637+00:00
-- url     : https://prove2.me/submissions/3aa01928-5ef6-40fc-8032-1e2e26d4be55

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE
import Theorems.hex_21.hex_df.Thm_DenseClusteringDyadicV3_int_pow_nonneg

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => rw [Int.pow_zero, Int.pow_zero]; omega
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have h1 : a ^ k * a ≤ b ^ k * a := Int.mul_le_mul_of_nonneg_right ih ha
    have hb_pow : 0 ≤ b ^ k := int_pow_nonneg b (by omega) k
    have h2 : b ^ k * a ≤ b ^ k * b := Int.mul_le_mul_of_nonneg_left hab hb_pow
    omega
