-- Prove2me | solution 1 for Auto.aux_caseOne_multiset_sum_le_scaled
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T13:42:40.756128+00:00
-- url     : https://prove2.me/submissions/7e97471d-24d6-486d-a72b-93f50812ce62

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {α : Type*} (P : Multiset α)
    (f g : α → ℝ) (D : ℝ) (h : ∀ q ∈ P, f q ≤ D * g q) :
    (P.map f).sum ≤ D * (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
      have hP : ∀ q ∈ P, f q ≤ D * g q := by
        intro q hq
        exact h q (by simp [hq])
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
      exact add_le_add (h a (by simp)) (ih hP)
