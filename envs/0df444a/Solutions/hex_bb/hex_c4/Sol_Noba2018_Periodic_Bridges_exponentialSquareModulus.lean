-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.exponentialSquareModulus
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:24.9238+00:00
-- url     : https://prove2.me/submissions/959355dc-7928-4022-b343-e82c1ea240af

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a s E : ℝ) (hE : 0 < E)
    (hf : ContinuousAt f 0)
    (hGrowth : ∀ z ≥ a, |f z-f 0| ≤ E*(1+Real.exp (s*z)))
    (hTail : ∀ d > 0, ∃ C > 0, ∀ z : ℝ, d ≤ |z| →
      1+Real.exp (s*z) ≤ C*(Real.exp (s*z)-1)^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ z ≥ a, |f z-f 0| ≤ ε+C*(Real.exp (s*z)-1)^2 := by
  obtain ⟨d,hd,hNear⟩ := Metric.continuousAt_iff.mp hf ε hε
  obtain ⟨C,hC,hFar⟩ := hTail d hd
  refine ⟨E*C, mul_pos hE hC, ?_⟩
  intro z hz
  by_cases h : |z| < d
  · have hh : |f z-f 0| < ε := by
      exact (by simpa only [Real.dist_eq] using hNear (x := z) (by rwa [Real.dist_eq, sub_zero]))
    exact hh.le.trans (le_add_of_nonneg_right (by positivity))
  · calc
      _ ≤ E*(1+Real.exp (s*z)) := hGrowth z hz
      _ ≤ E*(C*(Real.exp (s*z)-1)^2) := mul_le_mul_of_nonneg_left (hFar z (le_of_not_gt h)) hE.le
      _ ≤ _ := by rw [← mul_assoc]; exact le_add_of_nonneg_left hε.le
