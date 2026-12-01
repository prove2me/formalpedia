-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:53.16318+00:00
-- url     : https://prove2.me/submissions/a081548d-dcd1-40ff-8a96-92232fbf6364

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_82.hex_e2.Thm_ThreeFlow_Ends_not_mem_cut
public import Theorems.hex_08.hex_94.Thm_ThreeFlow_PairData_mem_cut_lift_iff
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_82.hex_6c.Thm_ThreeFlow_Inst_FortyData_q2_ne_p1
public import Theorems.hex_58.hex_ef.Thm_ThreeFlow_Inst_FortyData_ends_q2
public import Theorems.hex_b8.hex_e6.Thm_ThreeFlow_Inst_FortyData_u_ne_z
public import Theorems.hex_a8.hex_24.Thm_ThreeFlow_Inst_FortyData_b1_ne_z
public import Theorems.hex_e2.hex_b3.Thm_ThreeFlow_Inst_FortyData_b2_ne_z
public import Theorems.hex_8b.hex_af.Thm_ThreeFlow_Inst_FortyData_p1_mem_act
public import Theorems.hex_d2.hex_4b.Thm_ThreeFlow_Inst_FortyData_p2_mem_act
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_b9.hex_a3.Thm_ThreeFlow_PairData_bd_liftVal
public import Theorems.hex_9e.hex_bd.Thm_ThreeFlow_PairData_liftVal_ne
public import Theorems.hex_30.hex_b3.Thm_ThreeFlow_liftVal_of_ne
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
theorem _root_.solution (hsol : (I.forty u p1 q1 b1 p2 q2 b2).Solvable) : I.Solvable := by
  obtain ⟨f2, hf0, hfD, hfb⟩ := hsol
  set f1 := liftVal (liftPair I.M u p1 q1 b1) u p2 q2 b2 f2
  set f := liftVal I.M u p1 q1 b1 f1
  have huz := hF.u_ne_z
  refine ⟨f, fun e he => ?_, fun e he => ?_, ?_⟩
  · by_cases h1 : e = q1
    · subst h1
      refine hF.h1.liftVal_ne ?_
      rw [show f1 p1 = f2 p1 from liftVal_of_ne hF.q2_ne_p1.symm]
      exact hf0 p1 hF.p1_mem_act
    rw [show f e = f1 e from liftVal_of_ne h1]
    by_cases h2 : e = q2
    · subst h2
      exact hF.h2.liftVal_ne (hf0 p2 hF.p2_mem_act)
    rw [show f1 e = f2 e from liftVal_of_ne h2]
    exact hf0 e (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, he⟩⟩)
  · have hq1 : e ≠ q1 := by
      rintro rfl
      exact hF.h1.hq.not_mem_cut (Ne.symm huz) (Ne.symm hF.b1_ne_z) he
    have hq2 : e ≠ q2 := by
      rintro rfl
      exact hF.ends_q2.not_mem_cut (Ne.symm huz) (Ne.symm hF.b2_ne_z) he
    rw [show f e = f1 e from liftVal_of_ne hq1, show f1 e = f2 e from liftVal_of_ne hq2]
    refine hfD e ?_
    have hu1 : u ∉ ({I.z} : Finset V) := by simpa using huz
    have hb1 : b1 ∉ ({I.z} : Finset V) := by simpa using hF.b1_ne_z
    have hb2 : b2 ∉ ({I.z} : Finset V) := by simpa using hF.b2_ne_z
    change e ∈ (liftPair (liftPair I.M u p1 q1 b1) u p2 q2 b2).cut {I.z}
    rw [hF.h2.mem_cut_lift_iff hu1 hb2, hF.h1.mem_cut_lift_iff hu1 hb1]
    exact ⟨⟨he, hq1⟩, hq2⟩
  · rw [hF.h1.bd_liftVal f1, hF.h2.bd_liftVal f2]
    exact hfb
end ThreeFlow.Inst.FortyData
