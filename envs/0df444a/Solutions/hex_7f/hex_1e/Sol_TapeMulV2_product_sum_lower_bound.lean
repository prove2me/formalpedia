-- Prove2me | solution 1 for TapeMulV2.product_sum_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:42.740575+00:00
-- url     : https://prove2.me/submissions/e7556b0c-d0a0-4094-b39d-b54f4ec5e249

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Mathlib.Tactic
import Theorems.hex_a5.hex_bf.Thm_TapeMulV2_newtonIsqrt_correct

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem aux_ceil (m : Nat) (hm : 1 ≤ m) :
    1 ≤ ceilTwoSqrt m ∧ (ceilTwoSqrt m - 1) * (ceilTwoSqrt m - 1) < 4 * m ∧ 4 * m ≤ ceilTwoSqrt m * ceilTwoSqrt m := by
  have h := TapeMulV2.newtonIsqrt_correct (4 * m)
  simp only at h
  obtain ⟨h1, h2⟩ := h
  unfold ceilTwoSqrt
  simp only
  split_ifs with he
  · refine ⟨?_, ?_, he.ge⟩
    · rcases Nat.eq_zero_or_pos (newtonIsqrt (4 * m)) with h0 | h0
      · rw [h0] at he; omega
      · omega
    · rcases Nat.eq_zero_or_pos (newtonIsqrt (4 * m)) with h0 | h0
      · rw [h0] at he; omega
      · have : newtonIsqrt (4 * m) - 1 < newtonIsqrt (4 * m) := by omega
        calc (newtonIsqrt (4 * m) - 1) * (newtonIsqrt (4 * m) - 1)
            < newtonIsqrt (4 * m) * newtonIsqrt (4 * m) := Nat.mul_self_lt_mul_self this
          _ = 4 * m := he
  · refine ⟨by omega, ?_, h2.le⟩
    simp only [Nat.add_sub_cancel]
    exact lt_of_le_of_ne h1 he

theorem solution (m k b : Nat) (hm : 1 ≤ m) (hkb : m ≤ k * b) :
    ceilTwoSqrt m ≤ k + b := by 
  obtain ⟨h0, h1, h2⟩ := aux_ceil m hm
  by_contra hc
  push_neg at hc
  have hkb' : k + b ≤ ceilTwoSqrt m - 1 := by omega
  have h3 : (k + b) * (k + b) ≤ (ceilTwoSqrt m - 1) * (ceilTwoSqrt m - 1) := Nat.mul_le_mul hkb' hkb'
  nlinarith [sq_nonneg ((k:ℤ) - b)]
