-- Prove2me | solution 1 for DenseClusteringDyadicV3.bernoulli_cleared_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:50:22.189797+00:00
-- url     : https://prove2.me/submissions/e135154a-b912-4f12-a29c-924ae7ff878f

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE
import Theorems.hex_21.hex_df.Thm_DenseClusteringDyadicV3_int_pow_nonneg

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (q d : Int) (hq : 0 < q) (hd : 0 ≤ d) :
    ∀ N : Nat, q * (q + d) ^ N ≥ q ^ (N + 1) + (N : Int) * d * q ^ N := by
  intro N
  induction N with
  | zero =>
    rw [Int.pow_zero, Int.pow_zero, Int.pow_succ, Int.pow_zero]
    grind
  | succ m ih =>
    have hqp : 0 ≤ q + d := by omega
    have hmul : (q + d) * (q * (q + d) ^ m) ≥ (q + d) * (q ^ (m + 1) + (m : Int) * d * q ^ m) :=
      Int.mul_le_mul_of_nonneg_left ih hqp
    have hLHS : (q + d) * (q * (q + d) ^ m) = q * (q + d) ^ (m + 1) := by
      rw [Int.pow_succ]
      grind
    have hqm : 0 ≤ q ^ m := int_pow_nonneg q (by omega) m
    have hrem : 0 ≤ (m : Int) * (d * d) * q ^ m := by
      have hd2 : 0 ≤ d * d := Int.mul_nonneg hd hd
      have h1 : 0 ≤ (m : Int) * (d * d) := Int.mul_nonneg (by omega) hd2
      exact Int.mul_nonneg h1 hqm
    have hRHS : (q + d) * (q ^ (m + 1) + (m : Int) * d * q ^ m) =
        q ^ (m + 2) + ((m + 1 : Nat) : Int) * d * q ^ (m + 1) + (m : Int) * (d * d) * q ^ m := by
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      have hq1 : q ^ (m + 1) = q ^ m * q := Int.pow_succ q m
      have hq2 : q ^ (m + 2) = q ^ (m + 1) * q := Int.pow_succ q (m + 1)
      rw [hq2, hq1, hcast]
      grind
    rw [hLHS, hRHS] at hmul
    show q * (q + d) ^ (m + 1) ≥ q ^ (m + 2) + ((m + 1 : Nat) : Int) * d * q ^ (m + 1)
    omega
