-- Prove2me | solution 1 for HsVirial.signed_spanning_eq_signed_nbc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:53.780734+00:00
-- url     : https://prove2.me/submissions/c4d8e30d-383d-4707-b2d8-dfb54c6ad0ea

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Theorems.hex_61.hex_d9.Thm_HsVirial_badSpanningSum_zero

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution (M : Matroid α) :
    signedSpanningSum M = signedNBCSum M := by
  classical
  unfold signedSpanningSum signedNBCSum
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (spanningSubsets M) (IsNBCBad M)
    (fun A => matroidParitySign A.card)
  rw [← hsplit]
  have hbad :
      (∑ A ∈ spanningSubsets M with IsNBCBad M A,
        matroidParitySign A.card) = 0 := by
    simpa [badSpanningSubsets] using badSpanningSum_zero M
  rw [hbad]
  simp [nbcBaseSubsets]
end HsVirial
