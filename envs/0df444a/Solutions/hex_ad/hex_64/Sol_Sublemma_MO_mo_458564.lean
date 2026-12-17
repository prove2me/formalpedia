-- Prove2me | solution 1 for Sublemma.MO.mo_458564
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:09.971099+00:00
-- url     : https://prove2.me/submissions/f38b5a50-50f3-4f0b-a6a9-37dbf0fb2e1e

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (R : Type*) [Ring R] [IsSemisimpleRing R] (I : Ideal R),
    ∃ e : R, e*e = e ∧ I = Ideal.span {e} := by
  intro R _ _ I
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  exact ⟨e, he.eq, hI⟩
