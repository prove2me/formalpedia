-- Prove2me | solution 1 for AutobidInapprox.ros_one_bad_round
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:05:56.086335+00:00
-- url     : https://prove2.me/submissions/09177c4a-3222-4b1b-8693-cdbee31514e3

import Mathlib

noncomputable section
open Classical

theorem solution (T t' : ℕ) (hT : 1 ≤ T) (ht' : 2 ≤ t') (htT : t' ≤ T + 1)
    (g : ℕ → ℝ) (C : ℝ)
    (hpre : 0 ≤ ∑ τ ∈ Finset.Icc 1 (t' - 2), g τ)
    (hpost : ∀ τ ∈ Finset.Icc t' T, 0 ≤ g τ) (hC : -C ≤ g (t' - 1)) :
    g (t' - 1) ≤ ∑ τ ∈ Finset.Icc 1 T, g τ ∧
      -C / T ≤ (1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, g τ := by
  obtain ⟨k, rfl⟩ : ∃ k, t' = k + 2 := ⟨t' - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hpre
  have hk1 : k + 2 - 1 = k + 1 := by omega
  rw [hk1] at hC ⊢
  -- split [1, T] = [1, k] ∪ {k+1} ∪ [k+2, T]
  have hsplit : ∑ τ ∈ Finset.Icc 1 T, g τ =
      ∑ τ ∈ Finset.Icc 1 k, g τ + g (k + 1) + ∑ τ ∈ Finset.Icc (k + 2) T, g τ := by
    have h1 : ∑ τ ∈ Finset.Icc 1 T, g τ = ∑ τ ∈ Finset.Ioc 0 T, g τ := by
      congr 1
    have h2 : ∑ τ ∈ Finset.Icc 1 k, g τ = ∑ τ ∈ Finset.Ioc 0 k, g τ := by congr 1
    have h3 : ∑ τ ∈ Finset.Icc (k + 2) T, g τ = ∑ τ ∈ Finset.Ioc (k + 1) T, g τ := by
      congr 1; ext τ; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [h1, h2, h3, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ T),
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le k) (Nat.le_succ k)]
    simp [Finset.Ioc_self, Nat.Ioc_succ_singleton]
  have hpost' : 0 ≤ ∑ τ ∈ Finset.Icc (k + 2) T, g τ := Finset.sum_nonneg hpost
  have hmain : g (k + 1) ≤ ∑ τ ∈ Finset.Icc 1 T, g τ := by rw [hsplit]; linarith
  refine ⟨hmain, ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [one_div, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by linarith) hTpos.le
