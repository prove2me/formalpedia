-- Prove2me | solution 1 for GraphBlocks.blockCutGraph_reachable_of_walk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:05.295308+00:00
-- url     : https://prove2.me/submissions/650b0bb6-064a-48cb-a50d-f0a360f5dd26

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_cc.hex_93.Thm_GraphBlocks_isNonseparable_pair
public import Theorems.hex_45.hex_b4.Thm_GraphBlocks_exists_block_aux
public import Theorems.hex_c8.hex_8c.Thm_GraphBlocks_blockCutGraph_reachable_of_mem

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] {x y : V} (p : G.Walk x y) :
    ∀ B B' : {B : Set V // IsBlock G B}, x ∈ B.1 → y ∈ B'.1 →
      (blockCutGraph G).Reachable (Sum.inl B) (Sum.inl B') := by
  induction p with
  | nil => intro B B' hx hy; exact blockCutGraph_reachable_of_mem G B B' hx hy
  | @cons x c y h p ih =>
    intro B B' hx hy
    obtain ⟨D, hD, hsub⟩ := exists_block_aux (isNonseparable_pair h)
    exact (blockCutGraph_reachable_of_mem G B ⟨D, hD⟩ hx (hsub (Set.mem_insert _ _))).trans
      (ih ⟨D, hD⟩ B' (hsub (Set.mem_insert_of_mem _ rfl)) hy)
end GraphBlocks
