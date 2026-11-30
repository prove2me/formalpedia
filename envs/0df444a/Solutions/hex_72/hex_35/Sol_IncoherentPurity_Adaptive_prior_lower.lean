-- Prove2me | solution 1 for IncoherentPurity.Adaptive.prior_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:16:20.352153+00:00
-- url     : https://prove2.me/submissions/c2983ce2-43f5-42cc-9210-189a011aa2b0

import Theorems.hex_d1.hex_b7.Thm_IncoherentPurity_Adaptive_mixedness_lower
import Theorems.hex_5f.hex_f0.Thm_IncoherentPurity_Adaptive_spike_lower

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

theorem solution : ∃ (c ε₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ (N : ℕ) (P : Protocol d), Succeeds P N ε → c * (max ((d : ℝ)*Real.sqrt d/ε) (Real.sqrt d/ε^2)) ≤ (N : ℝ) := by
  obtain ⟨c1, e1, d1, hc1, he1, hd1, h1⟩ := mixedness_lower
  obtain ⟨c2, e2, d2, hc2, he2, hd2, h2⟩ := spike_lower
  refine ⟨min c1 c2, min e1 e2, max d1 d2, lt_min hc1 hc2, lt_min he1 he2,
    lt_max_of_lt_left hd1, ?_⟩
  intro d hd ε hε hεle N P hS
  have a1 := h1 d (le_trans (le_max_left _ _) hd) ε hε (le_trans hεle (min_le_left _ _)) N P hS
  have a2 := h2 d (le_trans (le_max_right _ _) hd) ε hε (le_trans hεle (min_le_right _ _)) N P hS
  have p1 : 0 ≤ (d : ℝ)*Real.sqrt d/ε := by positivity
  have p2 : 0 ≤ Real.sqrt d/ε^2 := by positivity
  rcases le_total ((d : ℝ)*Real.sqrt d/ε) (Real.sqrt d/ε^2) with h | h
  · rw [max_eq_right h]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) p2) a2
  · rw [max_eq_left h]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) p1) a1
