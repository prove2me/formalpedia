-- Prove2me | solution 1 for GraphBlocks.exists_isBlock_superset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:44:30.643256+00:00
-- url     : https://prove2.me/submissions/77cd0d81-5655-423f-b063-e0ab74500124

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_45.hex_b4.Thm_GraphBlocks_exists_block_aux

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] {S : Set V} (hS : IsNonseparable G S) :
    ∃ B : Set V, IsBlock G B ∧ S ⊆ B := by
  exact exists_block_aux hS
end GraphBlocks
