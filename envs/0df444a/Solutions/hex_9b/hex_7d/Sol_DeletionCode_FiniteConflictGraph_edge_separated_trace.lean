-- Prove2me | solution 1 for DeletionCode.FiniteConflictGraph.edge_separated_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:38:31.174914+00:00
-- url     : https://prove2.me/submissions/a4b9eeeb-2e74-46c9-b9cf-bc34d0823f31

import Definitions.hex_6c.hex_29.Def_DeletionCode_AlignmentTrace
import Definitions.hex_14.hex_6f.Def_DeletionCode_BoundedWitnessWalk
import Mathlib.Combinatorics.SimpleGraph.Basic
import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Theorems.hex_77.hex_4c.Thm_DeletionCode_FiniteConflictGraph_nonexceptional_trace
import Theorems.hex_62.hex_ed.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_end
import Theorems.hex_4a.hex_48.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_zero
import Theorems.hex_c9.hex_dd.Thm_DeletionCode_AlignmentTrace_trace_of_equal_length_confusability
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
open DeletionCode DeletionCode.FiniteConflictGraph
open HeaderRecovery AlignmentTrace EditAlignment
variable {n : ℕ} {H : Type*}
namespace DeletionCode.FiniteConflictGraph
theorem _root_.solution {t k : ℕ} {label : Bits n → H}
    {x y : Vertex t k label} (hxy : (graph t k label).Adj x y) :
    ∃ trace : Trace,
      trace.source = List.ofFn x.val ∧ trace.target = List.ofFn y.val ∧
      trace.deletions = t ∧ trace.insertions = t ∧
      Separated (4 * windowLength k) trace := by
  obtain ⟨output, hxout, hyout⟩ := hxy.2.1
  obtain ⟨d, trace, hd, hs, ht, hdel, hins⟩ :=
    trace_of_equal_length_confusability (List.ofFn x.val) (List.ofFn y.val)
      output n t (by simp) (by simp) hxout hyout
  have hfull := nonexceptional_trace x y.val hxy.1 hxy.2.2 d trace hd hs ht hdel hins
  exact ⟨trace, hs, ht, hfull⟩
end DeletionCode.FiniteConflictGraph
