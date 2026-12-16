-- Prove2me | solution 1 for Sublemma.MO.mo_188699
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:15.251386+00:00
-- url     : https://prove2.me/submissions/ecd452ee-34cf-4d12-a426-89dcc95d4cf3

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

theorem solution : ∀ (G : Type*) [CommGroup G] (f : G →* Equiv.Perm (Fin 3)),
    ¬ Function.Surjective f := by
  intro G _ f hf
  obtain ⟨g, hg⟩ := hf (Equiv.swap 0 1)
  obtain ⟨h, hh⟩ := hf (Equiv.swap 1 2)
  have key : f (g * h) = f (h * g) := by rw [mul_comm]
  rw [map_mul, map_mul, hg, hh] at key
  exact absurd key (by decide)
