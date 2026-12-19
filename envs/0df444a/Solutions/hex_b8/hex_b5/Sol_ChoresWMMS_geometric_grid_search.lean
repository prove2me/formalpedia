-- Prove2me | solution 1 for ChoresWMMS.geometric_grid_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:11.283263+00:00
-- url     : https://prove2.me/submissions/d90a65a6-10e2-44e7-922a-5d811e492e74

import Mathlib

theorem solution (n : ℕ) (L W δ : ℝ) (hL : 0 ≤ L) (hLW : L ≤ W) (hWn : W ≤ n * L) (hδ : 0 < δ) :
    ∃ k : ℕ, k ≤ ⌈((n : ℝ) - 1) / δ⌉₊ ∧ W ≤ L * (1 + δ) ^ k ∧ L * (1 + δ) ^ k ≤ (1 + δ) * W := by
  classical
  set K := ⌈((n : ℝ) - 1) / δ⌉₊ with hK
  have hKge : ((n : ℝ) - 1) / δ ≤ K := Nat.le_ceil _
  have hKmem : W ≤ L * (1 + δ) ^ K := by
    have hb : 1 + (K : ℝ) * δ ≤ (1 + δ) ^ K := one_add_mul_le_pow (by linarith) K
    have h1 : (n : ℝ) ≤ 1 + (K : ℝ) * δ := by
      have := (div_le_iff₀ hδ).mp hKge; linarith
    calc W ≤ n * L := hWn
      _ = L * n := by ring
      _ ≤ L * (1 + δ) ^ K := mul_le_mul_of_nonneg_left (le_trans h1 hb) hL
  have hex : ∃ k : ℕ, W ≤ L * (1 + δ) ^ k := ⟨K, hKmem⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hKmem, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    have hW0 : 0 ≤ W := le_trans hL hLW
    nlinarith
  · have hprev : ¬ W ≤ L * (1 + δ) ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    push Not at hprev
    have he : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
    rw [he, pow_succ, ← mul_assoc, mul_comm _ (1 + δ)]
    exact mul_le_mul_of_nonneg_left (le_of_lt hprev) (by linarith)
