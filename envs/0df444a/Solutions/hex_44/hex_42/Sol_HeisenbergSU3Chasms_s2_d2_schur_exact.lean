-- Prove2me | solution 1 for HeisenbergSU3Chasms.s2_d2_schur_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:06:03.55268+00:00
-- url     : https://prove2.me/submissions/d57b6271-347a-4d9f-89d1-1922c428f155

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open HeisenbergSU3Chasms

theorem sumN_eq_range (n : Nat) (f : Nat → Rat) :
    sumN n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Finset.sum_range_succ]

theorem solution (x y : Rat) :
    0 ≤ (x + y) * (x + y) ∧ (1 + (-1)) * (1 + (-1)) = (0 : Rat) := by
  exact ⟨mul_self_nonneg _, by norm_num⟩
