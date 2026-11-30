-- Prove2me | solution 1 for HsVirial.mem_badSpanningSubsets_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:17:05.430165+00:00
-- url     : https://prove2.me/submissions/ae091fcb-c364-405a-9c84-110c30723c50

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
namespace HsVirial
theorem _root_.solution {M : Matroid α} {A : Finset α} :
    A ∈ badSpanningSubsets M ↔
      A ∈ spanningSubsets M ∧ IsNBCBad M A := by
  classical
  simp [badSpanningSubsets]
end HsVirial
