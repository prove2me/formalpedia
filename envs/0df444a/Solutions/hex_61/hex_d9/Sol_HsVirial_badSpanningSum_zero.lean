-- Prove2me | solution 1 for HsVirial.badSpanningSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:11.982184+00:00
-- url     : https://prove2.me/submissions/ad793d4f-a592-4862-a938-6c8aea6bb4a1

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Theorems.hex_8e.hex_53.Thm_HsVirial_toggleEdge_ne
import Theorems.hex_ae.hex_a5.Thm_HsVirial_toggleEdge_sign
import Theorems.hex_cf.hex_1d.Thm_HsVirial_toggle_mem_badSpanningSubsets
import Theorems.hex_02.hex_60.Thm_HsVirial_toggle_bad_involutive

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution (M : Matroid α) :
    (∑ A ∈ badSpanningSubsets M, matroidParitySign A.card) = 0 := by
  classical
  let g : ∀ A, A ∈ badSpanningSubsets M → Finset α := fun A hA =>
    toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2)
  apply Finset.sum_involution g
  · intro A hA
    change matroidParitySign A.card +
      matroidParitySign (g A hA).card = 0
    rw [show g A hA =
        toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2) by rfl]
    rw [toggleEdge_sign]
    simp
  · intro A hA _
    change toggleEdge A
      (leastNBCandidate M A (mem_badSpanningSubsets hA).2) ≠ A
    exact toggleEdge_ne A _
  · intro A hA
    simpa [g] using toggle_bad_involutive hA
  · intro A hA
    simpa [g] using toggle_mem_badSpanningSubsets hA
end HsVirial
