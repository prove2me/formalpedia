-- Prove2me | solution 1 for DeletionCode.SupportBlockCount.edge_in_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:24:53.982013+00:00
-- url     : https://prove2.me/submissions/88819c45-9d0f-4f24-afb7-18200a4a7fbb

import Definitions.hex_eb.hex_04.Def_DeletionCode_BlockPartition
import Definitions.hex_d5.hex_77.Def_DeletionCode_SupportInclusion
import Definitions.hex_a3.hex_35.Def_DeletionCode_SupportBlockCount
import Theorems.hex_ef.hex_de.Thm_DeletionCode_SupportBlockCount_edge_block_witness
import Theorems.hex_61.hex_16.Thm_DeletionCode_BlockPartition_blocks_support_disjoint
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
attribute [local simp] DeletionCode.BlockPartition.mem_attachedBlocks
attribute [local simp] DeletionCode.BlockPartition.mem_blockOf
attribute [local simp] DeletionCode.BlockPartition.mem_blocks
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk



set_option autoImplicit true
open DeletionCode DeletionCode.SupportBlockCount
open HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph ConnectedBlocks
open BlockPartition SupportComponents
namespace DeletionCode.SupportBlockCount
theorem _root_.solution {k : ℕ} (G B : RuleSet k) (hB : B ∈ blocks G)
    {u v : Vertex (windowLength k)} (he : RuleSetEdge G u v)
    (hu : Incident B u) : RuleSetEdge B u v := by
  classical
  obtain ⟨C, hC, heC, huC, _⟩ := edge_block_witness G he
  have hBC : B = C := by
    by_contra hne
    exact blocks_support_disjoint G B hB C hC hne u hu huC
  simpa only [hBC] using heC
end DeletionCode.SupportBlockCount
