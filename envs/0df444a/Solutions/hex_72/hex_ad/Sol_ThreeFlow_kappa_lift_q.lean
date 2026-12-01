-- Prove2me | solution 1 for ThreeFlow.kappa_lift_q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:22:56.10317+00:00
-- url     : https://prove2.me/submissions/9380d00f-3355-4a18-b3f7-9199277602fa

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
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
theorem _root_.solution (g : E → ZMod 3) (x : V) : kappa (liftPair M u p q b) g x q = 0 := by
  simp [kappa, liftPair]
end ThreeFlow
