-- Prove2me | solution 1 for ThreeFlow.PairData.liftVal_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:24:16.000171+00:00
-- url     : https://prove2.me/submissions/ce1b84f2-d5a2-42f0-b22a-21aa51fc9605

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_b7.hex_c9.Thm_ThreeFlow_Ends_kappa_one
public import Theorems.hex_f4.hex_4e.Thm_ThreeFlow_PairData_ends_lift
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
variable {M : MG V E} {u a b : V} {p q : E}
namespace ThreeFlow
namespace PairData
theorem _root_.solution (h : PairData M u p q a b) {f' : E → ZMod 3} (hp : f' p ≠ 0) :
    liftVal M u p q b f' q ≠ 0 := by
  simp only [liftVal, Function.update_self]
  have h1 := h.hq.symm.kappa_one (Ne.symm h.hub)
  have h2 := h.ends_lift.symm.kappa_one (Ne.symm h.hab)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simpa using hp
end PairData
end ThreeFlow
