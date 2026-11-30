-- Prove2me | solution 1 for HsVirial.toggleEdge_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:09.56625+00:00
-- url     : https://prove2.me/submissions/4a0a4afd-02cd-4285-8829-de3fa7d5a7e2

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
theorem _root_.solution (A : Finset α) (e : α) : toggleEdge A e ≠ A := by
  by_cases h : e ∈ A <;> simp [toggleEdge, h]
end HsVirial
