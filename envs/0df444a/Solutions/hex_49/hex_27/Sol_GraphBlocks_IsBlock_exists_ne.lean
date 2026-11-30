-- Prove2me | solution 1 for GraphBlocks.IsBlock.exists_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:42:28.157991+00:00
-- url     : https://prove2.me/submissions/e6648713-7c09-4835-9906-4b427244751f

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks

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
theorem _root_.solution {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B') (hne : B ≠ B')
    {v : V} (hv' : v ∈ B') : ∃ a ∈ B, a ≠ v := by
  by_contra h
  push Not at h
  exact hne (hB.2 B' (fun a ha => h a ha ▸ hv') hB'.1).symm
end IsBlock
end GraphBlocks
