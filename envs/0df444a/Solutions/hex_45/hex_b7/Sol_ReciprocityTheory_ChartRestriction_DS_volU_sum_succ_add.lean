-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.volU_sum_succ_add
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:57:32.470151+00:00
-- url     : https://prove2.me/submissions/ed795cff-502f-4567-a1ba-25924fabc30a

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators

set_option autoImplicit false

theorem solution (p q : ℕ) : ∑ i ∈ range (p + q), (i + 1) =
    ∑ i ∈ range p, (i + 1) + ∑ i ∈ range q, (i + 1) + p * q := by
  induction p with
    | zero => simp
    | succ p ih =>
        rw [Nat.succ_add]
        rw [Finset.sum_range_succ]
        rw [ih]
        rw [Finset.sum_range_succ]
        ring
