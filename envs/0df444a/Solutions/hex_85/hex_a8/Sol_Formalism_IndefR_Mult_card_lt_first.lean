-- Prove2me | solution 1 for Formalism.IndefR.Mult.card_lt_first
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T21:30:24.466699+00:00
-- url     : https://prove2.me/submissions/09dba23f-f3ce-484d-9385-a37142d8d742

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution {n : ℕ} (p q : ℕ) (hpq : p + q = n) :
    (Finset.univ.filter fun a : Fin n => decide ((a : ℕ) < p) = true).card = p := by
  classical
  have hp : p ≤ n := by
    rw [← hpq]
    exact Nat.le_add_right p q
  let f : Fin p → Fin n := fun a => ⟨(a : ℕ), Nat.lt_of_lt_of_le a.2 hp⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    simpa [f] using congrArg Fin.val hab
  have hfilter :
      (Finset.univ.filter fun a : Fin n => decide ((a : ℕ) < p) = true) =
        (Finset.univ : Finset (Fin p)).image f := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      decide_eq_true_eq]
    constructor
    · intro hb
      exact ⟨⟨b.1, hb⟩, by apply Fin.ext; rfl⟩
    · rintro ⟨a, rfl⟩
      simpa [f] using a.2
  rw [hfilter]
  simp [Finset.card_image_of_injective, hf]
