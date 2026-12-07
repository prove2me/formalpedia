-- Prove2me | solution 2 for ThreeFlow.Inst.FortyData.act_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:49.558166+00:00
-- url     : https://prove2.me/submissions/7d83202b-2389-4ac9-9339-299d1407822b

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF
theorem solution : (I.forty u p1 q1 b1 p2 q2 b2).M.act = (I.M.act.erase q1).erase q2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
