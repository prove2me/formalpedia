-- Prove2me | solution 1 for HsVirial.card_toggleEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:53.157652+00:00
-- url     : https://prove2.me/submissions/6c974dbd-2d86-4cac-9690-ce9860af62ff

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
omit [Fintype α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution (A : Finset α) (e : α) :
    (toggleEdge A e).card = if e ∈ A then A.card - 1 else A.card + 1 := by
  by_cases h : e ∈ A <;> simp [toggleEdge, h]
end HsVirial
