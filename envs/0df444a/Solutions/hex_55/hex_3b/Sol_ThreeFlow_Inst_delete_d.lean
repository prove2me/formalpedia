-- Prove2me | solution 1 for ThreeFlow.Inst.delete_d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:10:34.511494+00:00
-- url     : https://prove2.me/submissions/965d68fa-2e5c-4f4c-94af-5d2e098a92f1

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_8a.hex_b8.Thm_ThreeFlow_cut_card_delE

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution (I : Inst V E) (e : E) (s : ZMod 3) (A : Finset V) :
    (I.delete e s).d A = I.d A - chi I.M A e := by
  have := cut_card_delE I.M e A
  simp only [d, delete]
  omega
end ThreeFlow.Inst
