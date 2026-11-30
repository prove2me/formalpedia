-- Prove2me | solution 1 for RootFieldNumerics.GeoComb.toMultiset_word
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T13:55:28.567545+00:00
-- url     : https://prove2.me/submissions/e6339c09-4a59-4db4-8782-b4a0a76f31c1

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset

open scoped BigOperators

set_option autoImplicit false

theorem solution {J : Type} {d : ℕ} (w : Fin d → J) :
    Finsupp.toMultiset (∑ k, Finsupp.single (w k) 1 : J →₀ ℕ) = Finset.univ.val.map w := by
  classical
  have hadd (f g : J →₀ ℕ) :
      Finsupp.toMultiset (f + g) = Finsupp.toMultiset f + Finsupp.toMultiset g := by
    first | exact map_add _ _ _ | simpa | exact?
  have hsingle (a : J) : Finsupp.toMultiset (Finsupp.single a 1) = ({a} : Multiset J) := by
    first
    | simpa
    | simpa [Finsupp.toMultiset_single]
    | simpa [Finsupp.toMultiset, Finsupp.sum_single_index]
    | ext b
      by_cases h : a = b
      · subst b
        simp
      · simp [Finsupp.single_apply, h, Ne.symm h]
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => first | simpa | simp [Finsupp.toMultiset]
  | @insert k s hk ih =>
    have he : insert k s = Finset.cons k s hk := by
      first | exact (Finset.cons_eq_insert k s hk).symm | ext i <;> simp
    have hv : (insert k s).val = Multiset.cons k s.val := congrArg Finset.val he
    rw [Finset.sum_insert hk, hadd, hsingle, ih, hv] <;>
      first | simpa | simpa [Multiset.map_cons, Multiset.singleton_add]
