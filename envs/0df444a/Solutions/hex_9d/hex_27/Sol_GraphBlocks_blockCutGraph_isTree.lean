-- Prove2me | solution 1 for GraphBlocks.blockCutGraph_isTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:49:11.966644+00:00
-- url     : https://prove2.me/submissions/16bf57b6-c1ff-48f0-a2ed-911a3117f5fb

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_02.hex_cb.Thm_GraphBlocks_isNonseparable_singleton
public import Theorems.hex_45.hex_b4.Thm_GraphBlocks_exists_block_aux
public import Theorems.hex_89.hex_75.Thm_GraphBlocks_blockCutGraph_adj_inl_inr
public import Theorems.hex_c8.hex_3d.Thm_GraphBlocks_blockCutGraph_not_adj_inl_inl
public import Theorems.hex_6d.hex_9e.Thm_GraphBlocks_blockCutGraph_not_adj_inr_inr
public import Theorems.hex_be.hex_4d.Thm_GraphBlocks_blockCutGraph_reachable_of_walk
public import Theorems.hex_85.hex_62.Thm_GraphBlocks_blockCutGraph_exists_block
public import Theorems.hex_40.hex_5a.Thm_GraphBlocks_blockCutGraph_not_reachable

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] (hconn : G.Connected) : (blockCutGraph G).IsTree := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x⟩ := hconn.nonempty
    obtain ⟨B0, hB0, -⟩ := exists_block_aux (G := G) (isNonseparable_singleton x)
    have : Nonempty ({B : Set V // IsBlock G B} ⊕ {v : V // IsCutVertex G v}) :=
      ⟨Sum.inl ⟨B0, hB0⟩⟩
    refine Connected.mk fun X Y => ?_
    obtain ⟨B, z, hz, hXB⟩ := blockCutGraph_exists_block G X
    obtain ⟨B', z', hz', hYB'⟩ := blockCutGraph_exists_block G Y
    exact hXB.trans ((blockCutGraph_reachable_of_walk G (hconn.preconnected z z').some B B' hz
      hz').trans hYB'.symm)
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro X Y hXY
    rw [isBridge_iff]
    rcases X with D | w <;> rcases Y with D' | w'
    · exact absurd hXY (blockCutGraph_not_adj_inl_inl G D D')
    · exact blockCutGraph_not_reachable G D w' ((blockCutGraph_adj_inl_inr G D w').1 hXY)
    · rw [Sym2.eq_swap]
      exact fun h => blockCutGraph_not_reachable G D' w
        ((blockCutGraph_adj_inl_inr G D' w).1 hXY.symm) h.symm
    · exact absurd hXY (blockCutGraph_not_adj_inr_inr G w w')
end GraphBlocks
