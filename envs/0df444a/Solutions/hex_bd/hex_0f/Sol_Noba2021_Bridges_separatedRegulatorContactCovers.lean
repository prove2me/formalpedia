-- Prove2me | solution 1 for Noba2021.Bridges.separatedRegulatorContactCovers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:43:41.72493+00:00
-- url     : https://prove2.me/submissions/0386ced2-6b20-47e4-ae7b-a2a8ce41bf8a

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem solution (a b : ℝ) (ha : 0 < a) (hab : |b-a| < a/6)
    (u v : ℝ → ℝ) (huv : ∀ t ≥ 0, |u t-v t| < a/6)
    (μ ν : Measure ℝ)
    (hμ : μ {t : ℝ | 0 ≤ t ∧ v t = b}ᶜ = 0)
    (hν : ν {t : ℝ | 0 ≤ t ∧ v t = 0}ᶜ = 0) :
    let S := {t : ℝ | t < 0 ∨ u t < 2*a/3}
    let T := {t : ℝ | t < 0 ∨ a/3 < u t}
    S ∪ T = univ ∧ μ S = 0 ∧ ν T = 0 := by
  intro S T
  refine ⟨?_, ?_, ?_⟩
  · ext t
    simp only [S, T, mem_union, mem_setOf_eq, mem_univ, iff_true]
    by_cases h : u t < 2*a/3
    · exact Or.inl (Or.inr h)
    · right; right; push_neg at h; linarith
  · apply measure_mono_null _ hμ
    intro t ht
    simp only [S, mem_setOf_eq] at ht
    simp only [mem_compl_iff, mem_setOf_eq, not_and]
    intro h0 hv
    have h1 := huv t h0
    rw [abs_lt] at h1 hab
    rcases ht with ht | ht
    · linarith
    · rw [hv] at h1; linarith [h1.1, h1.2, hab.1]
  · apply measure_mono_null _ hν
    intro t ht
    simp only [T, mem_setOf_eq] at ht
    simp only [mem_compl_iff, mem_setOf_eq, not_and]
    intro h0 hv
    have h1 := huv t h0
    rw [abs_lt] at h1
    rcases ht with ht | ht
    · linarith
    · rw [hv] at h1; linarith [h1.1, h1.2]
