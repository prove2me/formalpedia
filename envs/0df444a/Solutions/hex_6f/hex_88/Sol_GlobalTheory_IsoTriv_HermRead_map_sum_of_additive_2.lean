-- Prove2me | solution 2 for GlobalTheory.IsoTriv.HermRead.map_sum_of_additive
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T18:27:46.963614+00:00
-- url     : https://prove2.me/submissions/eae90fa2-3240-4dc8-9103-e633a5e753c0

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution {M Q : Type} [AddCommMonoid M] [AddCommGroup Q] (p : M → Prop) (h0 : p 0)
    (hp : ∀ x y, p x → p y → p (x + y)) (f : M → Q) (hf : ∀ x y, p x → p y → f (x + y) = f x + f y)
    {β : Type} (s : Finset β) (x : β → M) (hx : ∀ b, p (x b)) :
    p (∑ b ∈ s, x b) ∧ f (∑ b ∈ s, x b) = ∑ b ∈ s, f (x b) := by
  classical
  have hf0 : f 0 = 0 := by
    have h : f 0 = f 0 + f 0 := by
      simpa only [zero_add] using hf 0 0 h0 h0
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by simpa only [add_zero] using h.symm)
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using And.intro h0 hf0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    constructor
    · exact hp _ _ (hx a) ih.1
    · rw [hf _ _ (hx a) ih.1, ih.2]
