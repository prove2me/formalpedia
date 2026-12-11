-- Prove2me | solution 1 for TapeMulV2.theta_sqrt_log_beats_linear
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:44.70567+00:00
-- url     : https://prove2.me/submissions/043cdb24-e6fe-45f2-8f0c-3722ee8967dd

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
theorem aux_log (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by norm_num) h

theorem solution (C n : Nat) (_hC : 1 ≤ C) (hn : 2 ^ (C * C + 1) ≤ n) :
    C * n < n * ceilTwoSqrt (Nat.log2 n) := by 
  have hL := aux_log _ _ hn
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hn
  obtain ⟨h0, h1, h2⟩ := aux_ceil (Nat.log2 n) (by nlinarith)
  have hc : C < ceilTwoSqrt (Nat.log2 n) := by
    by_contra h; push_neg at h
    have := Nat.mul_le_mul h h
    nlinarith
  rw [mul_comm C n]
  exact Nat.mul_lt_mul_of_pos_left hc hn0
