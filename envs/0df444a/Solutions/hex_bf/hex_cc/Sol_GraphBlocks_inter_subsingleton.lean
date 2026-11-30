-- Prove2me | solution 1 for GraphBlocks.inter_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:20:00.499131+00:00
-- url     : https://prove2.me/submissions/fd374bbe-ce98-4624-a967-9da4de7b0726

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_81.hex_44.Thm_GraphBlocks_IsBlock_eq_of_mem_of_mem

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B')
    (hne : B ≠ B') : (B ∩ B').Subsingleton := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  by_contra hxy
  exact hne (hB.eq_of_mem_of_mem hB' hx hx' hy hy' hxy)
end GraphBlocks
