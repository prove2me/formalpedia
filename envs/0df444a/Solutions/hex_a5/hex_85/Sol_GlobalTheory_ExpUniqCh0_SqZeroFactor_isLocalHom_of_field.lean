-- Prove2me | solution 1 for GlobalTheory.ExpUniqCh0.SqZeroFactor.isLocalHom_of_field
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:57:29.150078+00:00
-- url     : https://prove2.me/submissions/63dfe70e-9162-4e45-8604-e2b3782469e1

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution {S R : Type} [Field S] [CommRing R] [Nontrivial R] (f : S →+* R) : IsLocalHom f := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have : a = 0 := by simpa using h
  subst this
  simp at ha
