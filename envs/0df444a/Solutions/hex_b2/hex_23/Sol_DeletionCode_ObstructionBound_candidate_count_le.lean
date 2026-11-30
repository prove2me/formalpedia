-- Prove2me | solution 1 for DeletionCode.ObstructionBound.candidate_count_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:04:10.489673+00:00
-- url     : https://prove2.me/submissions/00cfccdd-cbed-482e-b632-507fcfc41810

import Definitions.hex_75.hex_ec.Def_DeletionCode_ObstructionProbability
import Definitions.hex_db.hex_d0.Def_DeletionCode_WitnessCost
import Definitions.hex_10.hex_f3.Def_DeletionCode_ObstructionBound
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
import Theorems.hex_8d.hex_0f.Thm_DeletionCode_IntegerTorusMap_jointHash_apply
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
import Theorems.hex_8b.hex_0d.Thm_DeletionCode_WitnessCost_cost_le
import Theorems.hex_6d.hex_48.Thm_DeletionCode_WitnessCounting_candidate_card_bound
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
attribute [local simp] DeletionCode.IntegerTorusMap.jointHash_apply
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk



set_option autoImplicit true
open DeletionCode DeletionCode.ObstructionBound
open MeasureTheory Windows HeaderRecovery SignedSupport SignedRuleCount
open CircleUniform WitnessCounting ObstructionProbability
open scoped BigOperators ENNReal
namespace DeletionCode.ObstructionBound
theorem _root_.solution (t : ℕ) (ht : 2 ≤ t) (x : Letters) (n k R : ℕ)
    (hR : 2 ≤ R) (hx : KUnique x n k) (hn : 1 ≤ n)
    (hbonus : windowLength k < R → n ≤ 2 ^ R)
    (hL : 4 * t + 2 ≤ windowLength k) (hcut : R ≤ cutoff t k) :
    Nat.card {U : RuleSet k // Candidate t x n k R U} ≤ (scale t n k) ^ R := by
  calc
    _ ≤ 2 ^ R * (2 * t * R + 1) * n ^ ((2 * t - 1) * R) *
        (windowLength k * R) ^ (CountExponent.exponent t * R) :=
      candidate_card_bound t ht x n k R hR hx hn hbonus
    _ = n ^ ((2 * t - 1) * R) *
        (2 ^ R * (2 * t * R + 1) * (windowLength k * R) ^ (CountExponent.exponent t * R)) := by ring
    _ ≤ n ^ ((2 * t - 1) * R) * (windowLength k) ^ (WitnessCost.exponent t * R) :=
      Nat.mul_le_mul_left _ (WitnessCost.cost_le t (windowLength k) R hL hcut)
    _ = _ := by simp only [scale, mul_pow, ← pow_mul]
end DeletionCode.ObstructionBound
