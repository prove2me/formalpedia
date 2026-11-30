-- Prove2me | solution 1 for DeletionCode.TraceSpectrumAssembly.hybrid_increment_of_not_edit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:53:13.437528+00:00
-- url     : https://prove2.me/submissions/b1442d57-d797-4c59-837f-07b2f6597460

import Definitions.hex_a1.hex_ca.Def_DeletionCode_TraceEditData
import Definitions.hex_4d.hex_05.Def_DeletionCode_TraceMatchedSuffix
import Definitions.hex_6a.hex_d8.Def_DeletionCode_SpectrumPrefixChange
import Definitions.hex_db.hex_84.Def_DeletionCode_TraceSpectrumAssembly
import Theorems.hex_46.hex_d1.Thm_DeletionCode_TraceSpectrumAssembly_hybrid_before
import Theorems.hex_da.hex_27.Thm_DeletionCode_TraceSpectrumAssembly_hybrid_after
import Theorems.hex_62.hex_ed.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_end
import Theorems.hex_4a.hex_48.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_zero
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_8e.hex_f0.Thm_DeletionCode_CatalogueAlgebra_rational_neg
import Theorems.hex_83.hex_83.Thm_DeletionCode_CatalogueAlgebra_rational_zero
import Theorems.hex_e6.hex_bc.Thm_DeletionCode_ComponentFibers_mem_fiber
import Theorems.hex_a6.hex_5b.Thm_DeletionCode_FiniteRelationBlocks_mem_selectedBlocks
import Theorems.hex_d5.hex_c4.Thm_DeletionCode_FiniteWalkRules_rational_step
import Theorems.hex_7a.hex_6e.Thm_DeletionCode_FiniteWalkRules_selectedRules_empty
import Theorems.hex_3c.hex_5f.Thm_DeletionCode_FiniteWalkRules_selectedRules_insert
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_end
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_zero
attribute [local simp] DeletionCode.BlockPartition.mem_attachedBlocks
attribute [local simp] DeletionCode.BlockPartition.mem_blockOf
attribute [local simp] DeletionCode.BlockPartition.mem_blocks
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_neg
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_zero
attribute [local simp] DeletionCode.ComponentFibers.mem_fiber
attribute [local simp] DeletionCode.FiniteRelationBlocks.mem_selectedBlocks
attribute [local simp] DeletionCode.FiniteWalkRules.rational_step
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_empty
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_insert
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk



set_option autoImplicit true
open DeletionCode DeletionCode.TraceSpectrumAssembly
open AlignmentTrace FiniteConflictGraph TraceEditData SignedSupport
open SpectrumPrefixChange TraceMatchedSuffix
open scoped BigOperators
namespace DeletionCode.TraceSpectrumAssembly
theorem _root_.solution (trace : Trace) (i : Fin trace.length)
    (hnot : ¬ EditIndex trace i) (L : ℕ) (g : Gram L) :
    spectrum (hybrid trace (i.val + 1)) L g - spectrum (hybrid trace i.val) L g = 0 := by
  cases hc : trace.get i with
  | matched bit =>
    rw [hybrid_after, hybrid_before, hc]
    simp only [Trace.source, Trace.target, List.append_assoc, List.singleton_append, sub_self]
  | deletion bit =>
    exact False.elim (hnot (by simp only [EditIndex, hc, Column.isEdit]))
  | insertion bit =>
    exact False.elim (hnot (by simp only [EditIndex, hc, Column.isEdit]))
end DeletionCode.TraceSpectrumAssembly
