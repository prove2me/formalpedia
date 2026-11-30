-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:39:44.67713+00:00
-- url     : https://prove2.me/submissions/a1f8efe2-679f-4134-9450-b2c498f1b418

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution {β α : Type*} [Fintype β] [Fintype α] [DecidableEq β] (g : β → ℝ) (hg : ∀ z, 0 ≤ g z)
    (F : α → β) (hF : Function.Injective F) : ∑ a, g (F a) ≤ ∑ z, g z := by
  classical
  calc
    ∑ a, g (F a) = Finset.sum (Finset.univ.image F) g := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      rw [hF hxy]
    _ ≤ ∑ z, g z := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hg z)
