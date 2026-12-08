-- Prove2me | solution 1 for Gratzer2026.between_isSublattice
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:17.952156+00:00
-- url     : https://prove2.me/submissions/33b73391-758d-45f1-84b3-9dbb0af45b4a

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

theorem solution {α : Type*} [Lattice α] (S : Sublattice α)
    (hcomp : ∀ x, x ∉ S → ∀ y, x ≤ y ∨ y ≤ x) (T : Set α) (hST : (S : Set α) ⊆ T) :
    ∃ T' : Sublattice α, (T' : Set α) = T := by
  refine ⟨{ carrier := T, supClosed' := ?_, infClosed' := ?_ }, rfl⟩
  · intro a ha b hb
    by_cases has : a ∈ S
    · by_cases hbs : b ∈ S
      · exact hST (S.supClosed has hbs)
      · rcases hcomp b hbs a with h | h
        · rw [sup_eq_left.2 h]; exact ha
        · rw [sup_eq_right.2 h]; exact hb
    · rcases hcomp a has b with h | h
      · rw [sup_eq_right.2 h]; exact hb
      · rw [sup_eq_left.2 h]; exact ha
  · intro a ha b hb
    by_cases has : a ∈ S
    · by_cases hbs : b ∈ S
      · exact hST (S.infClosed has hbs)
      · rcases hcomp b hbs a with h | h
        · rw [inf_eq_right.2 h]; exact hb
        · rw [inf_eq_left.2 h]; exact ha
    · rcases hcomp a has b with h | h
      · rw [inf_eq_left.2 h]; exact ha
      · rw [inf_eq_right.2 h]; exact hb


