-- Prove2me | solution 1 for GMCPBandit.Regret.explore_mean_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:32.357569+00:00
-- url     : https://prove2.me/submissions/8f0f4e57-2995-4463-8536-abd426b8ff24

import Mathlib

namespace GMCPBandit.Regret

private lemma hl_harm_upper (T : ℕ) : ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) ≤ 1 + Real.log T := by
  have h := harmonic_le_one_add_log T
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

private lemma hl_harm_lower (T : ℕ) : Real.log ((T : ℝ) + 1) ≤ ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) := by
  have h := log_add_one_le_harmonic T
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution (t0 : ℝ) (ht0 : 1 ≤ t0) (T : ℕ) :
    t0 * (Real.log ((T : ℝ) + 1) - 1 - Real.log t0) ≤ ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) := by
  classical
  set m := ⌊t0⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast ht0)
  have hmt : (m : ℝ) ≤ t0 := Nat.floor_le (by linarith)
  have hmt' : t0 < (m : ℝ) + 1 := Nat.lt_floor_add_one t0
  have hpt : ∀ s ∈ Finset.Icc 1 T, t0 * (1 / (s : ℝ)) - (if s ≤ m then t0 * (1 / (s : ℝ)) else 0) ≤
      min 1 (t0 / s) := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    split_ifs with hsm
    · rw [sub_self]; exact le_min zero_le_one (by positivity)
    · push Not at hsm
      have hsr : t0 < s := by
        have : (m : ℝ) + 1 ≤ s := by exact_mod_cast hsm
        linarith
      have : t0 / s ≤ 1 := by rw [div_le_one (by linarith)]; exact hsr.le
      rw [min_eq_right this, sub_zero, mul_one_div]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hsub : ∑ s ∈ Finset.Icc 1 T, (if s ≤ m then t0 * (1 / (s : ℝ)) else 0) ≤
      t0 * ∑ s ∈ Finset.Icc 1 m, (1 / (s : ℝ)) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => by positivity)
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
    exact ⟨hs.1.1, hs.2⟩
  have hHm := hl_harm_upper m
  have hlogm : Real.log m ≤ Real.log t0 :=
    Real.log_le_log (by exact_mod_cast hm1) hmt
  have hHT := hl_harm_lower T
  have ht0p : 0 ≤ t0 := by linarith
  have h1 : t0 * (Real.log ((T : ℝ) + 1) - 1 - Real.log t0) ≤
      t0 * ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) - t0 * ∑ s ∈ Finset.Icc 1 m, (1 / (s : ℝ)) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) ht0p
  linarith

