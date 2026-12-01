-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.q2_ne_q1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:31:40.149676+00:00
-- url     : https://prove2.me/submissions/4df36154-d1d0-4261-b1fe-dbcd50339c68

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
namespace ThreeFlow.Inst.FortyData
theorem _root_.solution : q2 ≠ q1 := ne_of_mem_erase hF.h2.hq.1
end ThreeFlow.Inst.FortyData
