-- Prove2me | solution 1 for TapeMulV2.product_sum_exact_attainment
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:43.644666+00:00
-- url     : https://prove2.me/submissions/c419e7c2-c72a-4240-9fb8-db6e5729f266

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

theorem solution (m : Nat) (hm : 1 ≤ m) :
    let s := ceilTwoSqrt m
    let k := s / 2
    let b := s - s / 2
    1 ≤ k ∧ 1 ≤ b ∧ k + b = s ∧ m ≤ k * b := by 
  obtain ⟨h0, h1, h2⟩ := aux_ceil m hm
  simp only
  generalize ceilTwoSqrt m = s at h0 h1 h2 ⊢
  have hs2 : 2 ≤ s := by
    by_contra h; push_neg at h
    interval_cases s <;> omega
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' s <;> subst ht
  · rw [show 2 * t / 2 = t by omega, show 2 * t - t = t by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    nlinarith
  · rw [show (2 * t + 1) / 2 = t by omega, show 2 * t + 1 - t = t + 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have h3 : 4 * m ≤ 4 * (t * t + t) + 1 := by nlinarith
    have h4 : t * (t + 1) = t * t + t := by ring
    rw [h4]
    generalize t * t = u at h3 ⊢
    omega
