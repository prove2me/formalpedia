-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.ends_q2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:31:30.751157+00:00
-- url     : https://prove2.me/submissions/85421414-b7ba-4e4e-a6ec-c4c594d82a4d

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_23.hex_dd.Thm_ThreeFlow_Ends_of_lift
public import Theorems.hex_82.hex_6c.Thm_ThreeFlow_Inst_FortyData_q2_ne_p1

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
namespace ThreeFlow.Inst.FortyData
theorem _root_.solution : Ends I.M q2 u b2 := hF.h2.hq.of_lift hF.q2_ne_p1
end ThreeFlow.Inst.FortyData
