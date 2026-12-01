-- Prove2me | solution 1 for ThreeFlow.Inst.neg_good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:48:01.86461+00:00
-- url     : https://prove2.me/submissions/e4e3a0ec-9c6e-4ee3-bf74-b20ba67ad2b8

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_ac.hex_f9.Thm_ThreeFlow_Inst_neg_bs
public import Theorems.hex_c4.hex_35.Thm_ThreeFlow_Inst_rootOK_neg
public import Theorems.hex_33.hex_97.Thm_ThreeFlow_Inst_cutOK_neg
public import Theorems.hex_fd.hex_9a.Thm_SixFlow_MG_bd_neg
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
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
theorem _root_.solution (hI : I.Good) : I.neg.Good where
  z_mem := hI.z_mem
  ends := hI.ends
  β_out v hv := by simp [neg, hI.β_out v hv]
  sum_β := by simp [neg, sum_neg_distrib, hI.sum_β]
  D_ne e he := by simpa [neg] using hI.D_ne e he
  D_bd := by
    change I.M.bd (-I.D) I.z = -I.β I.z
    rw [MG.bd_neg, Pi.neg_apply, hI.D_bd]
  root := rootOK_neg.mpr hI.root
  cuts A hA hne hAW := by
    change CutOK (I.d A) (I.neg.bs A)
    rw [neg_bs, cutOK_neg]
    exact hI.cuts A hA hne hAW
end ThreeFlow.Inst
