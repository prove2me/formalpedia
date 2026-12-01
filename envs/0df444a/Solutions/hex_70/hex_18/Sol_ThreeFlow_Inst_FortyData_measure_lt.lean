-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.measure_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:52.618969+00:00
-- url     : https://prove2.me/submissions/8172f12a-1e35-468f-a13c-7441e6322149

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_72.hex_ab.Thm_ThreeFlow_Inst_FortyData_d_z
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_6e.hex_26.Thm_ThreeFlow_rootOK_le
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
theorem _root_.solution (hI : I.Good) :
    (I.forty u p1 q1 b1 p2 q2 b2).measure < I.measure := by
  have hS : (I.S.erase u).card + 1 = I.S.card := card_erase_add_one (mem_W.mp hF.hu).2
  have hA1 : (I.M.act.erase q1).card + 1 = I.M.act.card := card_erase_add_one hF.h1.hq.1
  have hA2 : ((I.M.act.erase q1).erase q2).card + 1 = (I.M.act.erase q1).card :=
    card_erase_add_one hF.h2.hq.1
  have hd := hF.d_z
  have h7 := rootOK_le hI.root
  simp only [measure] at *
  change 8 * ((I.S.erase u).card + ((I.M.act.erase q1).erase q2).card) +
    (7 - (I.forty u p1 q1 b1 p2 q2 b2).d {I.z}) < _
  simp only [d] at hd h7 ⊢
  omega
end ThreeFlow.Inst.FortyData
