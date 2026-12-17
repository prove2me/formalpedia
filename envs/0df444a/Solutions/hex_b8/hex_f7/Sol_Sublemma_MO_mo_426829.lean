-- Prove2me | solution 1 for Sublemma.MO.mo_426829
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:23.59737+00:00
-- url     : https://prove2.me/submissions/ec0229d2-c8ae-4851-ad87-dab36e56d134

import Mathlib
import Definitions.hex_3b.hex_47.Def_Sublemma_Rem_mo_426829

set_option autoImplicit false

open Problem

theorem solution :
    ∀ {A B : Type*} (f : A → B),
      (∀ (S : Set A) (T : Set B), Set.image f S ⊆ T ↔ S ⊆ Set.preimage f T) ∧
      (∀ (T : Set B) (S : Set A), Set.preimage f T ⊆ S ↔ T ⊆ fStar f S) := by
  intro A B f
  refine ⟨fun S T => Set.image_subset_iff, fun T S => ⟨?_, ?_⟩⟩
  · intro h b hb a ha
    subst ha
    exact h hb
  · intro h a ha
    exact h ha a rfl
