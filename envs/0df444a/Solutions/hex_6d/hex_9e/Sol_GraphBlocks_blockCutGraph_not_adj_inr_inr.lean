-- Prove2me | solution 1 for GraphBlocks.blockCutGraph_not_adj_inr_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:49:21.821364+00:00
-- url     : https://prove2.me/submissions/f1b23e7c-b244-48bc-8cea-f2534b23e242

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution (c c' : {v : V // IsCutVertex G v}) :
    ¬ (blockCutGraph G).Adj (Sum.inr c) (Sum.inr c') := by
  simp [blockCutGraph, fromRel_adj]
end GraphBlocks
