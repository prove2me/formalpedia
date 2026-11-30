-- Prove2me | solution 1 for ThreeSum.RawIncidences.rightBucket_of_signature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:25:17.716574+00:00
-- url     : https://prove2.me/submissions/fafbb74b-5a37-4a30-a756-2fdca4da0bc5

import Definitions.hex_a7.hex_c9.Def_Submission_ThreeSum_GlobalEncoding
import Definitions.hex_8d.hex_f3.Def_Submission_ThreeSum_Arithmetic
import Definitions.hex_2e.hex_a7.Def_Submission_ThreeSum_Histograms
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases
import Definitions.hex_ec.hex_6c.Def_Submission_ThreeSum_RawIncidences
import Theorems.hex_45.hex_51.Thm_ThreeSum_RawIncidences_tupleRight_of_signature
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices



set_option autoImplicit false
open ThreeSum ThreeSum.RawIncidences
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalCoverBounds
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace ThreeSum.RawIncidences
theorem _root_.solution {h J : ℕ} (P d : ℤ) (C : Finset γ) (c : γ → ℤ)
    {s t : ChoiceTuple h J} (he : rightSignature s = rightSignature t) :
    rightBucket P d C c s = rightBucket P d C c t := by
  simp only [rightBucket, tupleRight_of_signature he]
end ThreeSum.RawIncidences
