-- Prove2me | solution 1 for Lean4LPD.DiscardWitness.first_rotation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:44:19.144372+00:00
-- url     : https://prove2.me/submissions/6ce27f86-14cc-4ce0-b1eb-8e415200d70a

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
public import Theorems.hex_03.hex_d0.Thm_Lean4LPD_DiscardWitness_isSelfAdjoint_G
public import Theorems.hex_6c.hex_9f.Thm_Lean4LPD_DiscardWitness_sympForm_G_P
public import Theorems.hex_64.hex_35.Thm_Lean4LPD_DiscardWitness_phaseMul_G_P
public import Theorems.hex_89.hex_47.Thm_Lean4LPD_PauliString_cls_fst
public import Theorems.hex_6b.hex_cd.Thm_Lean4LPD_PauliString_cls_herm
public import Theorems.hex_de.hex_c4.Thm_Lean4LPD_PauliString_cls_snd
public import Theorems.hex_75.hex_50.Thm_Lean4LPD_PauliString_coeffVec_apply
public import Theorems.hex_40.hex_ed.Thm_Lean4LPD_PauliString_herm_x
public import Theorems.hex_11.hex_9d.Thm_Lean4LPD_PauliString_herm_z
public import Theorems.hex_78.hex_ad.Thm_Lean4LPD_PauliString_mem_antiSites
public import Theorems.hex_0d.hex_d9.Thm_Lean4LPD_PauliString_mem_highSet
public import Theorems.hex_86.hex_17.Thm_Lean4LPD_PauliString_mem_support
public import Theorems.hex_bc.hex_8e.Thm_Lean4LPD_PauliString_pauliNorm_sq
public import Theorems.hex_9c.hex_51.Thm_Lean4LPD_PauliString_pauli_rotation_branch_anticommute_hermitian
public import Theorems.hex_d5.hex_74.Thm_Lean4LPD_PauliString_phaseMul_eq_phaseMul_iff
public import Theorems.hex_7a.hex_21.Thm_Lean4LPD_PauliString_phaseMul_eq_self_iff
public import Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
public import Theorems.hex_95.hex_9e.Thm_Lean4LPD_PauliString_phaseMul_x
public import Theorems.hex_30.hex_cb.Thm_Lean4LPD_PauliString_phaseMul_z
public import Theorems.hex_f8.hex_2b.Thm_Lean4LPD_PauliString_phaseMul_zero
public import Theorems.hex_0b.hex_1e.Thm_Lean4LPD_PauliString_restr_apply
public import Theorems.hex_6d.hex_d2.Thm_Lean4LPD_PauliString_restr_univ
public import Theorems.hex_02.hex_e5.Thm_Lean4LPD_PauliString_site_mul
public import Theorems.hex_48.hex_bd.Thm_Lean4LPD_PauliString_site_one
public import Theorems.hex_d3.hex_2c.Thm_Lean4LPD_PauliString_site_phaseMul
public import Theorems.hex_e7.hex_17.Thm_Lean4LPD_PauliString_sympForm_mul_self_right
public import Theorems.hex_00.hex_49.Thm_Lean4LPD_PauliString_sympForm_phaseMul_left
public import Theorems.hex_00.hex_88.Thm_Lean4LPD_PauliString_sympForm_phaseMul_right
public import Theorems.hex_5b.hex_6a.Thm_Lean4LPD_PauliString_sympForm_self
public import Theorems.hex_39.hex_d3.Thm_Lean4LPD_PauliString_toMatrix_one
public import Theorems.hex_7a.hex_91.Thm_Lean4LPD_PauliString_toMatrix_phaseMul
public import Theorems.hex_b9.hex_b6.Thm_Lean4LPD_PauliString_trotterStepTraj_zero
public import Theorems.hex_30.hex_84.Thm_Lean4LPD_PauliString_trotterTraj_zero
public import Theorems.hex_61.hex_73.Thm_Lean4LPD_PauliString_weight_one
public import Theorems.hex_b0.hex_04.Thm_Lean4LPD_PauliString_weight_phaseMul
public import Theorems.hex_eb.hex_14.Thm_Lean4LPD_PauliString_wt_cls
public import Theorems.hex_31.hex_88.Thm_Lean4LPD_conj_negOnePow
public import Theorems.hex_7e.hex_2e.Thm_Lean4LPD_iPow_signPhase
public import Theorems.hex_06.hex_81.Thm_Lean4LPD_iPow_two
public import Theorems.hex_01.hex_70.Thm_Lean4LPD_negOnePow_mul_self
public import Theorems.hex_8c.hex_c0.Thm_Lean4LPD_negOnePow_one
public import Theorems.hex_ab.hex_8e.Thm_Lean4LPD_negOnePow_zero
public import Theorems.hex_c7.hex_60.Thm_Lean4LPD_norm_iPow
public import Theorems.hex_a3.hex_18.Thm_Lean4LPD_rungWeight_one
public import Theorems.hex_31.hex_9d.Thm_Lean4LPD_star_negOnePow
attribute [local simp] Lean4LPD.PauliString.cls_fst
attribute [local simp] Lean4LPD.PauliString.cls_herm
attribute [local simp] Lean4LPD.PauliString.cls_snd
attribute [local simp] Lean4LPD.PauliString.coeffVec_apply
attribute [local simp] Lean4LPD.PauliString.herm_x
attribute [local simp] Lean4LPD.PauliString.herm_z
attribute [local simp] Lean4LPD.PauliString.mem_antiSites
attribute [local simp] Lean4LPD.PauliString.mem_highSet
attribute [local simp] Lean4LPD.PauliString.mem_support
attribute [local simp] Lean4LPD.PauliString.pauliNorm_sq
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_phaseMul_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_self_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_phase
attribute [local simp] Lean4LPD.PauliString.phaseMul_x
attribute [local simp] Lean4LPD.PauliString.phaseMul_z
attribute [local simp] Lean4LPD.PauliString.phaseMul_zero
attribute [local simp] Lean4LPD.PauliString.restr_apply
attribute [local simp] Lean4LPD.PauliString.restr_univ
attribute [local simp] Lean4LPD.PauliString.site_mul
attribute [local simp] Lean4LPD.PauliString.site_one
attribute [local simp] Lean4LPD.PauliString.site_phaseMul
attribute [local simp] Lean4LPD.PauliString.sympForm_mul_self_right
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_left
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_right
attribute [local simp] Lean4LPD.PauliString.sympForm_self
attribute [local simp] Lean4LPD.PauliString.toMatrix_one
attribute [local simp] Lean4LPD.PauliString.toMatrix_phaseMul
attribute [local simp] Lean4LPD.PauliString.trotterStepTraj_zero
attribute [local simp] Lean4LPD.PauliString.trotterTraj_zero
attribute [local simp] Lean4LPD.PauliString.weight_one
attribute [local simp] Lean4LPD.PauliString.weight_phaseMul
attribute [local simp] Lean4LPD.PauliString.wt_cls
attribute [local simp] Lean4LPD.conj_negOnePow
attribute [local simp] Lean4LPD.iPow_signPhase
attribute [local simp] Lean4LPD.iPow_two
attribute [local simp] Lean4LPD.negOnePow_mul_self
attribute [local simp] Lean4LPD.negOnePow_one
attribute [local simp] Lean4LPD.negOnePow_zero
attribute [local simp] Lean4LPD.norm_iPow
attribute [local simp] Lean4LPD.rungWeight_one
attribute [local simp] Lean4LPD.star_negOnePow



set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
namespace Lean4LPD.DiscardWitness
theorem _root_.solution :
    rot (toMatrix G) (Real.pi / 2) * toMatrix P * rot (toMatrix G) (-(Real.pi / 2))
      = toMatrix Q := by
  rw [pauli_rotation_branch_anticommute_hermitian isSelfAdjoint_G sympForm_G_P,
    Real.cos_pi_div_two, Real.sin_pi_div_two, phaseMul_G_P]
  simp
end Lean4LPD.DiscardWitness
