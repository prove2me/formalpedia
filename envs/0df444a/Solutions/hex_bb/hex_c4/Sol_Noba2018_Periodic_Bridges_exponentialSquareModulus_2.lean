-- Prove2me | solution 2 for Noba2018.Periodic.Bridges.exponentialSquareModulus
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:27:09.234035+00:00
-- url     : https://prove2.me/submissions/34b5cd2a-b272-4c33-945a-aa95ae76ff66

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a s E : ℝ) (hE : 0 < E)
    (hf : ContinuousAt f 0)
    (hGrowth : ∀ z ≥ a, |f z - f 0| ≤ E * (1 + Real.exp (s * z)))
    (hTail : ∀ d > 0, ∃ C > 0, ∀ z : ℝ, d ≤ |z| →
      1 + Real.exp (s * z) ≤ C * (Real.exp (s * z) - 1) ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ z ≥ a, |f z - f 0| ≤ ε + C * (Real.exp (s * z) - 1) ^ 2 := by
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  obtain ⟨C₀, hC₀pos, hC₀⟩ := hTail δ hδpos
  refine ⟨E * C₀, mul_pos hE hC₀pos, ?_⟩
  intro z hz
  have hsq : 0 ≤ (Real.exp (s * z) - 1) ^ 2 := sq_nonneg _
  by_cases hzsmall : |z| < δ
  · have hdist : dist z (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero]
      exact hzsmall
    have hlt := hδ hdist
    rw [Real.dist_eq] at hlt
    have hCnn : 0 ≤ (E * C₀) * (Real.exp (s * z) - 1) ^ 2 :=
      mul_nonneg (mul_pos hE hC₀pos).le hsq
    linarith [hlt.le]
  · have hzge : δ ≤ |z| := le_of_not_gt hzsmall
    have h1 := hGrowth z hz
    have h2 := hC₀ z hzge
    calc |f z - f 0| ≤ E * (1 + Real.exp (s * z)) := h1
      _ ≤ E * (C₀ * (Real.exp (s * z) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hE.le
      _ = (E * C₀) * (Real.exp (s * z) - 1) ^ 2 := by ring
      _ ≤ ε + (E * C₀) * (Real.exp (s * z) - 1) ^ 2 :=
          le_add_of_nonneg_left hε.le
