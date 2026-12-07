-- Prove2me | solution 2 for card_offset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:14.32171+00:00
-- url     : https://prove2.me/submissions/3c9e584d-a1a2-4ccb-bc1d-68d9c93fdbf7

module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Int.Star
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Definitions.hex_97.hex_d3.Def_BirthdayNonbacktracking_Solution
set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
noncomputable section
variable {V : Type*} [Fintype V]
variable (d : ℕ) [NeZero d]
theorem solution : Fintype.card (Offset d) = d - 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
