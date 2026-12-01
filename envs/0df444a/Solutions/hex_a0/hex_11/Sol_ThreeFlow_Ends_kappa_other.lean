-- Prove2me | solution 1 for ThreeFlow.Ends.kappa_other
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:23:17.914043+00:00
-- url     : https://prove2.me/submissions/0d383ba1-617c-474d-a5ca-1800819e3dee

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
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
theorem _root_.solution (h : Ends M e a b) (g : E → ZMod 3) {x : V} (hxa : x ≠ a)
    (hxb : x ≠ b) : kappa M g x e = 0 := by
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [kappa, h.1, h1, h2, Ne.symm hxa, Ne.symm hxb]
end Ends
end ThreeFlow
