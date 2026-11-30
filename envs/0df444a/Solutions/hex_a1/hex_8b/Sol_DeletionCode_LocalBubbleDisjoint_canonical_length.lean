-- Prove2me | solution 1 for DeletionCode.LocalBubbleDisjoint.canonical_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:45:49.537114+00:00
-- url     : https://prove2.me/submissions/484a977a-e92c-464d-8fc9-d4ff4aa41a5c

import Definitions.hex_15.hex_0e.Def_DeletionCode_SingleEditBubbles
import Definitions.hex_26.hex_8c.Def_DeletionCode_EditLocality
import Definitions.hex_e6.hex_d8.Def_DeletionCode_LocalBubbleDisjoint
import Theorems.hex_62.hex_ed.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_end
import Theorems.hex_4a.hex_48.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_zero
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_5b.hex_e4.Thm_DeletionCode_BubbleContextGeometry_lengths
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
open DeletionCode DeletionCode.LocalBubbleDisjoint
open Windows HeaderRecovery CatalogueWords RunBubbleConstruction
open SingleEditOrigins BubbleContextGeometry SpectrumLocalization
variable {k pos : ℕ} {source target : List Bool} {orientation : Orientation}
namespace DeletionCode.LocalBubbleDisjoint
theorem _root_.solution (p : LocalBubble k source target pos orientation) (side : Bool) :
    (pathWord p side).length = (canonicalEdit p side).outputLength p.bubble.negativeWord.length := by
  cases side with
  | false => rfl
  | true =>
    have hlength := lengths p.bubble
    cases ho : p.bubble.orientation <;>
      simp only [pathWord, ite_true, canonicalEdit, ho,
        BubbleWord.positiveWord, BubbleWord.negativeWord, Edit.outputLength] <;> omega
end DeletionCode.LocalBubbleDisjoint
