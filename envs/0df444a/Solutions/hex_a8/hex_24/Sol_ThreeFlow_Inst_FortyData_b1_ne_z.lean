-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.b1_ne_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:29:59.708918+00:00
-- url     : https://prove2.me/submissions/4fd6a359-1a49-4843-ba25-90a42c53f7ab

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W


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
theorem _root_.solution : b1 ≠ I.z := (mem_W.mp hF.hb1).1
end ThreeFlow.Inst.FortyData
