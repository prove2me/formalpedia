-- Prove2me | solution 1 for GraphBlocks.IsBlock.eq_of_mem_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:12:28.323697+00:00
-- url     : https://prove2.me/submissions/18f44beb-5ce2-4ec2-baaa-efdea3c6e2a5

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_43.hex_f7.Thm_GraphBlocks_two_le_ncard_of_mem
public import Theorems.hex_1e.hex_f4.Thm_GraphBlocks_IsBlock_eq_of_two_le_inter

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
namespace IsBlock
theorem _root_.solution [Finite V] {B B' : Set V} (hB : IsBlock G B)
    (hB' : IsBlock G B') {x y : V} (hx : x ∈ B) (hx' : x ∈ B') (hy : y ∈ B) (hy' : y ∈ B')
    (hxy : x ≠ y) : B = B' :=
  hB.eq_of_two_le_inter hB' (two_le_ncard_of_mem ⟨hx, hx'⟩ ⟨hy, hy'⟩ hxy)
end IsBlock
end GraphBlocks
