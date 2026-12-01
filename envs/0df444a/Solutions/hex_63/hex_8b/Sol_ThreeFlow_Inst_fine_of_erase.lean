-- Prove2me | solution 1 for ThreeFlow.Inst.fine_of_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:44:43.056398+00:00
-- url     : https://prove2.me/submissions/24b1f776-0f83-4959-b912-c9e4c95f7b25

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_9a.hex_5a.Thm_ThreeFlow_Inst_ne_W_of_not_mem
public import Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
public import Theorems.hex_af.hex_bc.Thm_ThreeFlow_Inst_fine_of

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hR htype hx
namespace ThreeFlow.Inst
theorem _root_.solution {Y : Finset V} (hYW : Y ⊆ I.W.erase x) (hY : Y.Nonempty) :
    Fine (I.d Y) (I.bs Y) :=
  fine_of hR htype (hYW.trans (erase_subset _ _)) hY
    (ne_W_of_not_mem hx (not_mem_of_sub_erase hYW))
end ThreeFlow.Inst
