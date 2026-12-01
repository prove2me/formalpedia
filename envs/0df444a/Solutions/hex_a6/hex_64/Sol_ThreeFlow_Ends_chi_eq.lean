-- Prove2me | solution 1 for ThreeFlow.Ends.chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:23:34.016168+00:00
-- url     : https://prove2.me/submissions/711cc0f8-c49c-4ce1-8068-563a9c46c611

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_37.hex_36.Thm_ThreeFlow_Ends_crosses_iff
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
variable {M : MG V E} {e : E} {a b : V}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (h : Ends M e a b) (A : Finset V) :
    chi M A e = if (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) then 1 else 0 := by
  simp only [chi, h.crosses_iff]
end Ends
end ThreeFlow
