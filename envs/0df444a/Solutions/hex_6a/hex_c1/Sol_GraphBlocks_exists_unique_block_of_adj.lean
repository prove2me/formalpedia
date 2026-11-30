-- Prove2me | solution 1 for GraphBlocks.exists_unique_block_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:19:57.664512+00:00
-- url     : https://prove2.me/submissions/78f89cda-50ad-435a-9898-0a06c02464f8

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_cc.hex_93.Thm_GraphBlocks_isNonseparable_pair
public import Theorems.hex_45.hex_b4.Thm_GraphBlocks_exists_block_aux
public import Theorems.hex_81.hex_44.Thm_GraphBlocks_IsBlock_eq_of_mem_of_mem

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] {u v : V} (h : G.Adj u v) :
    ∃! B : Set V, IsBlock G B ∧ u ∈ B ∧ v ∈ B := by
  obtain ⟨B, hB, hsub⟩ := exists_block_aux (isNonseparable_pair h)
  refine ⟨B, ⟨hB, hsub (Set.mem_insert _ _), hsub (Set.mem_insert_of_mem _ rfl)⟩, ?_⟩
  rintro B' ⟨hB', hu, hv⟩
  exact hB'.eq_of_mem_of_mem hB hu (hsub (Set.mem_insert _ _)) hv
    (hsub (Set.mem_insert_of_mem _ rfl)) (G.ne_of_adj h)
end GraphBlocks
