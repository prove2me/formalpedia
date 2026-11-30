-- Prove2me | solution 1 for GraphBlocks.rtg_reachable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:52:31.474584+00:00
-- url     : https://prove2.me/submissions/50d740c2-c34c-4a90-996f-1c135b77636c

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
theorem _root_.solution {U : Set V} {a b : V} (h : Relation.ReflTransGen (adjIn G U) a b) :
    G.Reachable a b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.2.2.reachable
end GraphBlocks
