-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.cut_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:31:48.995991+00:00
-- url     : https://prove2.me/submissions/153c0a9d-0844-4e65-8bb5-51372253608e

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_6f.hex_ae.Thm_ThreeFlow_PairData_cut_card
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.forty_z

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
theorem _root_.solution {B : Finset V} (huB : u ∉ B) :
    (I.forty u p1 q1 b1 p2 q2 b2).d B + (if a2 ∈ B ∧ b2 ∈ B then 2 else 0) +
      (if a1 ∈ B ∧ b1 ∈ B then 2 else 0) = I.d B := by
  have e2 := hF.h2.cut_card huB
  have e1 := hF.h1.cut_card huB
  simp only [d, forty]
  omega
end ThreeFlow.Inst.FortyData
