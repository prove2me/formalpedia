-- Prove2me | solution 1 for ThreeSum.TernaryPartitionCount.output_partition_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:10:13.990883+00:00
-- url     : https://prove2.me/submissions/f8049c0c-e635-4e75-919e-147737ee423f

import Definitions.hex_31.hex_22.Def_Submission_ThreeSum_TernaryTypeLowerBound
import Definitions.hex_c2.hex_49.Def_Submission_ThreeSum_LocalGraph
import Definitions.hex_40.hex_42.Def_Submission_ThreeSum_TernaryCoverPartitionLower
import Definitions.hex_b0.hex_a2.Def_Submission_ThreeSum_TernaryLocalParameters
import Mathlib.Tactic
import Definitions.hex_27.hex_3b.Def_Submission_ThreeSum_TernaryPartitionCount
import Theorems.hex_15.hex_62.Thm_ThreeSum_TernaryPartitionCount_canonical_output_lower
import Theorems.hex_76.hex_e2.Thm_P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
import Theorems.hex_21.hex_52.Thm_P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_5e.hex_f7.Thm_ThreeSum_TernaryCoverRegularity_left_mapEdge
import Theorems.hex_cd.hex_34.Thm_ThreeSum_TernaryCoverRegularity_left_swapEdge
import Theorems.hex_90.hex_54.Thm_ThreeSum_TernaryCoverRegularity_mapEdge_symm
import Theorems.hex_e2.hex_12.Thm_ThreeSum_TernaryCoverRegularity_output_mapEdge
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryCoverRegularity_reindex_symm
import Theorems.hex_d6.hex_19.Thm_ThreeSum_TernaryCoverRegularity_right_mapEdge
import Theorems.hex_cd.hex_a1.Thm_ThreeSum_TernaryCoverRegularity_right_swapEdge
import Theorems.hex_70.hex_f3.Thm_ThreeSum_TernaryCoverRegularity_same_type_perm
import Theorems.hex_d8.hex_c4.Thm_ThreeSum_TernaryCoverRegularity_swapEdge_swapEdge
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.mapEdge_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.output_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.reindex_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.swapEdge_swapEdge



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryPartitionCount
open Finset TernaryJointType TernaryCoverLocal TernaryCoverRegularity TernaryCoverOutputCap
open TernaryTypeLowerBound
namespace ThreeSum.TernaryPartitionCount
theorem _root_.solution (t r s : ℕ) (q : TritWord (t+2*r+3*s))
    (hq : HasType q (piType t r s)) :
    (2*r).choose r * ((3*s).choose (2*s) * (2*s).choose s) ≤
    Fintype.card (outputFiber (alphaType t r s) (piType t r s) q) := by
  classical
  obtain ⟨σ,hσ⟩ := same_type_perm (canonicalTarget_type t r s) hq
  let f : outputFiber (alphaType t r s) (piType t r s) (canonicalTarget t r s) →
      outputFiber (alphaType t r s) (piType t r s) q :=
    fun e => ⟨mapEdge σ e.val, by rw [output_mapEdge,e.property,hσ]⟩
  have hf : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    have hh := congrArg (fun x => mapEdge σ.symm x.val) h
    simpa [f] using hh
  exact (canonical_output_lower t r s).trans (Fintype.card_le_of_injective f hf)
end ThreeSum.TernaryPartitionCount
