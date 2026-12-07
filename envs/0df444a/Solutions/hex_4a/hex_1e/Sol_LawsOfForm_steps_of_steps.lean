-- Prove2me | solution 1 for LawsOfForm.steps_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:46:55.521652+00:00
-- url     : https://prove2.me/submissions/97d73558-4284-4118-9317-d989e273cbe0

import Mathlib.Algebra.Group.Defs -- statement
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs

set_option autoImplicit false

theorem solution :
    (∀ (M : Type) [Monoid M] (f b : M), f * f = f → f * b = 1 → f = 1) ∧
    (∃ (M : Type) (_ : Monoid M) (f : M), f * f = f ∧ f ≠ 1) ∧
    (∃ (M : Type) (_ : Monoid M) (f b : M), f * b = 1 ∧ f ≠ 1) := by
  refine ⟨fun M _ f b hff hfb => ?_, ⟨ℕ, inferInstance, 0, rfl, by decide⟩,
    ⟨Multiplicative ℤ, inferInstance, Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1), ?_, ?_⟩⟩
  · calc f = f * 1 := (mul_one f).symm
      _ = f * (f * b) := by rw [hfb]
      _ = (f * f) * b := (mul_assoc f f b).symm
      _ = f * b := by rw [hff]
      _ = 1 := hfb
  · rw [← ofAdd_add]; rfl
  · intro h
    have := congrArg Multiplicative.toAdd h
    simp at this

#print axioms solution
