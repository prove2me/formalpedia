-- Prove2me | solution 2 for TapeMulV2.theta_sqrt_log_beats_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:00:31.071049+00:00
-- url     : https://prove2.me/submissions/a7814156-54bd-433a-878f-2c6dcbe863cc

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_ed.hex_1b.Thm_TapeMulV2_ceilTwoSqrt_spec
import Theorems.hex_4d.hex_30.Thm_TapeMulV2_log2_ge_of_pow2_le

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (C n : Nat) (_hC : 1 ≤ C) (hn : 2 ^ (C * C + 1) ≤ n) :
    C * n < n * ceilTwoSqrt (Nat.log2 n) := by
  have hlog : C * C + 1 ≤ Nat.log2 n := log2_ge_of_pow2_le (C * C + 1) n hn
  have hm_pos : 1 ≤ Nat.log2 n := by omega
  have hspec := ceilTwoSqrt_spec (Nat.log2 n) hm_pos
  have hC_lt : C < ceilTwoSqrt (Nat.log2 n) := by
    match Nat.lt_or_ge C (ceilTwoSqrt (Nat.log2 n)) with
    | Or.inl hlt => exact hlt
    | Or.inr hle =>
        have hsq : ceilTwoSqrt (Nat.log2 n) * ceilTwoSqrt (Nat.log2 n) ≤ C * C :=
          Nat.mul_le_mul hle hle
        omega
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  rw [Nat.mul_comm C n]
  exact Nat.mul_lt_mul_of_pos_left hC_lt hn_pos
