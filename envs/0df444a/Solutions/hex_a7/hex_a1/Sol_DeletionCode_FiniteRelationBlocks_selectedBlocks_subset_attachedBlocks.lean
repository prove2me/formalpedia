-- Prove2me | solution 1 for DeletionCode.FiniteRelationBlocks.selectedBlocks_subset_attachedBlocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:31:05.864257+00:00
-- url     : https://prove2.me/submissions/dda0992e-cc1d-456d-b1d6-6b64c931d4da

import Definitions.hex_82.hex_89.Def_DeletionCode_RelationBlockSupport
import Definitions.hex_eb.hex_04.Def_DeletionCode_BlockPartition
import Definitions.hex_7f.hex_7f.Def_DeletionCode_RelationBlockSavings
import Definitions.hex_d0.hex_7e.Def_DeletionCode_FiniteRelationBlocks
import Theorems.hex_a6.hex_5b.Thm_DeletionCode_FiniteRelationBlocks_mem_selectedBlocks
import Theorems.hex_f7.hex_4c.Thm_DeletionCode_FiniteRelationBlocks_selected_block_meets
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_e6.hex_bc.Thm_DeletionCode_ComponentFibers_mem_fiber
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
attribute [local simp] DeletionCode.BlockPartition.mem_attachedBlocks
attribute [local simp] DeletionCode.BlockPartition.mem_blockOf
attribute [local simp] DeletionCode.BlockPartition.mem_blocks
attribute [local simp] DeletionCode.ComponentFibers.mem_fiber
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk


attribute [local simp] DeletionCode.FiniteRelationBlocks.mem_selectedBlocks

set_option autoImplicit true
open DeletionCode DeletionCode.FiniteRelationBlocks
open HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph BlockPartition
open scoped BigOperators
namespace DeletionCode.FiniteRelationBlocks
theorem _root_.solution {k : ℕ} (G I : RuleSet k) (hIG : I ⊆ G)
    (w : Gram (windowLength k) → ℤ)
    (a : (Gram (windowLength k) → ℤ) → ℚ)
    (hind : LinearIndependent ℚ (fun (u : G) g => (u.val g : ℚ)))
    (ha : ∀ u ∈ I, a u ≠ 0)
    (hrel : ∀ g, (w g : ℚ) = ∑ u ∈ I, a u * (u g : ℚ)) :
    selectedBlocks G I ⊆ attachedBlocks G w := by
  intro B hB
  exact (mem_attachedBlocks G B w).mpr
    ⟨((mem_selectedBlocks G I B).mp hB).1,
      selected_block_meets G I hIG w a hind ha hrel B hB⟩
end DeletionCode.FiniteRelationBlocks
