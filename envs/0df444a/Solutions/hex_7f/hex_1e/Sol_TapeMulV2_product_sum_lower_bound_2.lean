-- Prove2me | solution 2 for TapeMulV2.product_sum_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:48:46.675833+00:00
-- url     : https://prove2.me/submissions/1cd1673c-74d7-4390-935a-4c726dc0b6ad

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_ed.hex_1b.Thm_TapeMulV2_ceilTwoSqrt_spec
import Theorems.hex_58.hex_91.Thm_TapeMulV2_nat_amgm_sq

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (m k b : Nat) (hm : 1 ≤ m) (hkb : m ≤ k * b) :
    ceilTwoSqrt m ≤ k + b := by
  have hspec := ceilTwoSqrt_spec m hm
  have hamgm := nat_amgm_sq k b
  have h4m : 4 * m ≤ (k + b) * (k + b) := Nat.le_trans (Nat.mul_le_mul_left 4 hkb) hamgm
  match Nat.lt_or_ge (k + b) (ceilTwoSqrt m) with
  | Or.inr h => exact h
  | Or.inl hlt =>
      have hle : k + b ≤ ceilTwoSqrt m - 1 := by omega
      have hsq : (k + b) * (k + b) ≤ (ceilTwoSqrt m - 1) * (ceilTwoSqrt m - 1) :=
        Nat.mul_le_mul hle hle
      omega
