-- Prove2me | solution 1 for GraphBlocks.blockCutGraph_exists_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:34:27.264132+00:00
-- url     : https://prove2.me/submissions/06c892ce-19e7-4fea-a556-ef20aeaf6460

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
public import Theorems.hex_ca.hex_e1.Thm_GraphBlocks_isCutVertex_iff
public import Theorems.hex_89.hex_75.Thm_GraphBlocks_blockCutGraph_adj_inl_inr

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V]
    (X : {B : Set V // IsBlock G B} ⊕ {v : V // IsCutVertex G v}) :
    ∃ B : {B : Set V // IsBlock G B}, ∃ z ∈ B.1, (blockCutGraph G).Reachable X (Sum.inl B) := by
  rcases X with B | c
  · obtain ⟨z, hz⟩ := B.2.1.sconn.1
    exact ⟨B, z, hz, Reachable.refl _⟩
  · obtain ⟨B, -, hB, -, -, hcB, -⟩ := (isCutVertex_iff G c.1).1 c.2
    exact ⟨⟨B, hB⟩, c.1, hcB, ((blockCutGraph_adj_inl_inr G ⟨B, hB⟩ c).2 hcB).symm.reachable⟩
end GraphBlocks
