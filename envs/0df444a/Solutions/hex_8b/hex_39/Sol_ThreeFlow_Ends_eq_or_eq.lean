-- Prove2me | solution 1 for ThreeFlow.Ends.eq_or_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:29:44.28189+00:00
-- url     : https://prove2.me/submissions/81987422-e5a9-40b0-9d3c-f7789f10e0f9

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b x y : V}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (h : Ends M e a b) (h' : Ends M e x y) : x = a ∨ x = b := by
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp_all
end Ends
end ThreeFlow
