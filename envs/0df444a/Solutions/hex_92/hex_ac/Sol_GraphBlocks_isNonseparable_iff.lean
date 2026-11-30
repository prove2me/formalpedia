-- Prove2me | solution 1 for GraphBlocks.isNonseparable_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:23:43.547534+00:00
-- url     : https://prove2.me/submissions/24a6a681-f861-41d8-9bbb-3a43c3162a4e

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
public import Theorems.hex_99.hex_8b.Thm_ErdosRubinTaylor_connected_iff_sconn
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {S : Set V} : IsNonseparable G S ↔
    SConn G S ∧ ∀ x ∈ S, 3 ≤ S.ncard → SConn G (S \ {x}) := by
  simp only [IsNonseparable, connected_iff_sconn]
end GraphBlocks
