-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.d_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:53.799258+00:00
-- url     : https://prove2.me/submissions/a8299213-899a-497f-af4c-09fb3a501210

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_82.hex_e2.Thm_ThreeFlow_Ends_not_mem_cut
public import Theorems.hex_08.hex_94.Thm_ThreeFlow_PairData_mem_cut_lift_iff
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_58.hex_ef.Thm_ThreeFlow_Inst_FortyData_ends_q2
public import Theorems.hex_b8.hex_e6.Thm_ThreeFlow_Inst_FortyData_u_ne_z
public import Theorems.hex_a8.hex_24.Thm_ThreeFlow_Inst_FortyData_b1_ne_z
public import Theorems.hex_e2.hex_b3.Thm_ThreeFlow_Inst_FortyData_b2_ne_z
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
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
theorem _root_.solution : (I.forty u p1 q1 b1 p2 q2 b2).d {I.z} = I.d {I.z} := by
  have huB : u ∉ ({I.z} : Finset V) := by simpa using hF.u_ne_z
  have hb1 : b1 ∉ ({I.z} : Finset V) := by simpa using hF.b1_ne_z
  have hb2 : b2 ∉ ({I.z} : Finset V) := by simpa using hF.b2_ne_z
  simp only [d, forty]
  congr 1
  ext e
  rw [hF.h2.mem_cut_lift_iff huB hb2, hF.h1.mem_cut_lift_iff huB hb1]
  constructor
  · rintro ⟨⟨h, -⟩, -⟩
    exact h
  · intro h
    refine ⟨⟨h, ?_⟩, ?_⟩
    · rintro rfl
      exact hF.h1.hq.not_mem_cut hF.u_ne_z.symm hF.b1_ne_z.symm h
    · rintro rfl
      exact hF.ends_q2.not_mem_cut hF.u_ne_z.symm hF.b2_ne_z.symm h
end ThreeFlow.Inst.FortyData
