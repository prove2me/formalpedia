-- Prove2me | solution 1 for GlobalTheory.GenCxPt.transcendental_complex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:50:34.541194+00:00
-- url     : https://prove2.me/submissions/d255a4db-dab5-4ecc-ad04-8241a0bed44c

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : Algebra.Transcendental K ℂ := by
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro hK
  have h1 : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have h2 : Algebra.IsAlgebraic ℚ ℂ := Algebra.IsAlgebraic.trans ℚ K ℂ
  have h3 : Set.Countable {x : ℂ | IsAlgebraic ℚ x} := Algebraic.countable ℚ ℂ
  have h4 : ({x : ℂ | IsAlgebraic ℚ x}) = Set.univ := by
    ext x; simp [h2.isAlgebraic x]
  rw [h4] at h3
  exact not_countable_complex h3
