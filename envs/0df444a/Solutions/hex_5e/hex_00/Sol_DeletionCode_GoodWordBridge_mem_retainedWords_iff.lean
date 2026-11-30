-- Prove2me | solution 1 for DeletionCode.GoodWordBridge.mem_retainedWords_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:02:37.914722+00:00
-- url     : https://prove2.me/submissions/b83a0009-f00f-4b33-98a7-be6d6111ca0b

import Definitions.hex_52.hex_d6.Def_DeletionCode_CodeSelection
import Definitions.hex_45.hex_67.Def_DeletionCode_UniqueWordCount
import Definitions.hex_e9.hex_30.Def_DeletionCode_ExceptionalProbability
import Definitions.hex_75.hex_ec.Def_DeletionCode_ObstructionProbability
import Definitions.hex_74.hex_64.Def_DeletionCode_GoodWordBridge
import Theorems.hex_62.hex_ed.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_end
import Theorems.hex_4a.hex_48.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_zero
import Theorems.hex_90.hex_44.Thm_DeletionCode_BipartiteSelection_mem_goodVertices
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_8e.hex_f0.Thm_DeletionCode_CatalogueAlgebra_rational_neg
import Theorems.hex_83.hex_83.Thm_DeletionCode_CatalogueAlgebra_rational_zero
import Theorems.hex_e6.hex_bc.Thm_DeletionCode_ComponentFibers_mem_fiber
import Theorems.hex_ef.hex_19.Thm_DeletionCode_ConnectedBlocks_RuleAdjacent_symm
import Theorems.hex_8c.hex_2a.Thm_DeletionCode_EditAlignment_Script_trans
import Theorems.hex_44.hex_96.Thm_DeletionCode_ExceptionalProbability_mem_candidatePartners
import Theorems.hex_a6.hex_5b.Thm_DeletionCode_FiniteRelationBlocks_mem_selectedBlocks
import Theorems.hex_d5.hex_c4.Thm_DeletionCode_FiniteWalkRules_rational_step
import Theorems.hex_7a.hex_6e.Thm_DeletionCode_FiniteWalkRules_selectedRules_empty
import Theorems.hex_3c.hex_5f.Thm_DeletionCode_FiniteWalkRules_selectedRules_insert
import Theorems.hex_8d.hex_0f.Thm_DeletionCode_IntegerTorusMap_jointHash_apply
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
import Theorems.hex_1a.hex_61.Thm_DeletionCode_UniqueWordCount_mem_uniqueWords
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_end
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_zero
attribute [local simp] DeletionCode.BipartiteSelection.mem_goodVertices
attribute [local simp] DeletionCode.BlockPartition.mem_attachedBlocks
attribute [local simp] DeletionCode.BlockPartition.mem_blockOf
attribute [local simp] DeletionCode.BlockPartition.mem_blocks
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_neg
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_zero
attribute [local simp] DeletionCode.ComponentFibers.mem_fiber
attribute [local simp] DeletionCode.ExceptionalProbability.mem_candidatePartners
attribute [local simp] DeletionCode.FiniteRelationBlocks.mem_selectedBlocks
attribute [local simp] DeletionCode.FiniteWalkRules.rational_step
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_empty
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_insert
attribute [local simp] DeletionCode.IntegerTorusMap.jointHash_apply
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk



set_option autoImplicit true
open DeletionCode DeletionCode.GoodWordBridge
open Windows HeaderRecovery SignedSupport CircleHash ConflictGraphWitness
open ExceptionalProbability ObstructionProbability BipartiteSelection
variable {n : ℕ}
namespace DeletionCode.GoodWordBridge
theorem _root_.solution (t k Q : ℕ) (weights : Gram (windowLength k) → ℝ)
    (x : Bits n) :
    x ∈ retainedWords t k Q weights ↔
      ∃ v : Vertex (n := n) t Q (realWeightedHash weights), v.val = x ∧
        Good (graph t Q (realWeightedHash weights)) v := by
  classical
  constructor
  · intro hx
    obtain ⟨hxunique, houtside⟩ := Finset.mem_filter.mp hx
    have hunique := (UniqueWordCount.mem_uniqueWords x).mp hxunique
    have hnotExceptional : ¬ FiniteConflictGraph.Exceptional t k
        (wordLabel Q (realWeightedHash weights)) x := by
      intro h
      exact houtside (Or.inl h)
    let v : Vertex (n := n) t Q (realWeightedHash weights) := ⟨x, hunique, hnotExceptional⟩
    refine ⟨v, rfl, ?_⟩
    by_contra hnot
    apply houtside
    exact Or.inr ⟨v, rfl, hnot⟩
  · rintro ⟨v, hv, hgood⟩
    apply Finset.mem_filter.mpr
    refine ⟨(UniqueWordCount.mem_uniqueWords x).mpr ?_, ?_⟩
    · simpa only [hv] using v.property.1
    · intro hbad
      rcases hbad with hexceptional | hobstruction
      · change FiniteConflictGraph.Exceptional t k
          (wordLabel Q (realWeightedHash weights)) x at hexceptional
        apply v.property.2
        simpa only [hv] using hexceptional
      · obtain ⟨w, hw, hnot⟩ := hobstruction
        have hwv : w = v := Subtype.ext (hw.trans hv.symm)
        subst w
        exact hnot hgood
end DeletionCode.GoodWordBridge
