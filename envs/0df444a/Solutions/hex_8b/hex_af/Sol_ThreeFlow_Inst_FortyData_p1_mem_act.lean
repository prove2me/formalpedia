-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.p1_mem_act
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:22.209647+00:00
-- url     : https://prove2.me/submissions/94e85c50-7964-481a-a267-dd195b600a0a

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_82.hex_6c.Thm_ThreeFlow_Inst_FortyData_q2_ne_p1
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm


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
theorem _root_.solution : p1 ∈ (I.forty u p1 q1 b1 p2 q2 b2).M.act :=
  mem_erase.mpr ⟨hF.q2_ne_p1.symm, mem_erase.mpr ⟨hF.h1.hpq, hF.h1.hp.1⟩⟩
end ThreeFlow.Inst.FortyData
