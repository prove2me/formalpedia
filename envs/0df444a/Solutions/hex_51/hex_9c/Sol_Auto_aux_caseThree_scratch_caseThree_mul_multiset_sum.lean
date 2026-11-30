-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_mul_multiset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T21:31:05.453643+00:00
-- url     : https://prove2.me/submissions/0faf1e60-f273-44bf-a9cb-8d08a6b2d0b5

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {α : Type*} (a : ℝ) (P : Multiset α)
    (g : α → ℝ) :
    a * (P.map g).sum = (P.map fun q => a * g q).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons q P ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [mul_add, ih]
