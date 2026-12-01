-- Prove2me | solution 1 for ThreeFlow.Inst.acc_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:47:58.002416+00:00
-- url     : https://prove2.me/submissions/e5acf2bb-d9fc-4aaa-8062-ec8e95285a10

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_84.hex_ef.Thm_ThreeFlow_zmod3_cases
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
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
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : CutOK d b) (h40 : ¬ (d = 4 ∧ b = 0)) :
    (CutOK (d - 1) (b - 1) ∧ CutOK (d - 1) (b - -1)) ∨
      (TypeP d b ∧ CutOK (d - 1) (b - 1) ∧ ¬ CutOK (d - 1) (b - -1)) ∨
      (TypeN d b ∧ CutOK (d - 1) (b - -1) ∧ ¬ CutOK (d - 1) (b - 1)) := by
  unfold CutOK at h ⊢
  unfold TypeP TypeN
  rcases zmod3_cases b with rfl | rfl | rfl <;>
    simp (config := {decide := true}) at h h40 ⊢ <;> omega
end ThreeFlow.Inst
