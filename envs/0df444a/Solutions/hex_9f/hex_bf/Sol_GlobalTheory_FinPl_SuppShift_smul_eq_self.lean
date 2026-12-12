-- Prove2me | solution 1 for GlobalTheory.FinPl.SuppShift.smul_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:32:28.128223+00:00
-- url     : https://prove2.me/submissions/398a8810-6d96-43d2-92cd-9265b54004cb

import Mathlib

theorem solution {α : Type} {F : α → ℂ} (hF : F ≠ 0) {c : ℂ} (h : F = c • F) : c = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, F a ≠ 0 := by
    by_contra hh
    push_neg at hh
    exact hF (funext hh)
  have := congrFun h a
  simp only [Pi.smul_apply, smul_eq_mul] at this
  have h2 : (c - 1) * F a = 0 := by linear_combination -this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linear_combination h3
  · exact absurd h3 ha
