-- Prove2me | solution 1 for Lean4LPD.PauliString.pauliNorm_layerStep_error_le_model
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T08:20:18.186358+00:00
-- url     : https://prove2.me/submissions/0d90e2bc-3e1b-4f4c-a5ef-454dd8c55e34

module
public import Definitions.hex_b9.hex_c9.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerLadder
public import Definitions.hex_43.hex_18.Def_LeanPool_LowWeightPauliDynamics_Pauli_TruncationError
public import Definitions.hex_c0.hex_a7.Def_LeanPool_LowWeightPauliDynamics_Constants_AssemblyBound
public import Definitions.hex_9b.hex_f6.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerError
public import Theorems.hex_72.hex_8f.Thm_Lean4LPD_PauliString_layerBlockEnd_apply
public import Theorems.hex_b7.hex_28.Thm_Lean4LPD_PauliString_pauliNorm_layerStep_error_le_cZero
public import Theorems.hex_86.hex_84.Thm_Lean4LPD_PauliString_blockEnd_apply
public import Theorems.hex_89.hex_47.Thm_Lean4LPD_PauliString_cls_fst
public import Theorems.hex_6b.hex_cd.Thm_Lean4LPD_PauliString_cls_herm
public import Theorems.hex_de.hex_c4.Thm_Lean4LPD_PauliString_cls_snd
public import Theorems.hex_75.hex_50.Thm_Lean4LPD_PauliString_coeffVec_apply
public import Theorems.hex_0f.hex_3d.Thm_Lean4LPD_PauliString_cover_nil
public import Theorems.hex_40.hex_ed.Thm_Lean4LPD_PauliString_herm_x
public import Theorems.hex_11.hex_9d.Thm_Lean4LPD_PauliString_herm_z
public import Theorems.hex_b8.hex_6a.Thm_Lean4LPD_PauliString_jumpAct_apply
public import Theorems.hex_95.hex_7f.Thm_Lean4LPD_PauliString_jumpAct_zero
public import Theorems.hex_14.hex_e6.Thm_Lean4LPD_PauliString_mem_antiLayer
public import Theorems.hex_78.hex_ad.Thm_Lean4LPD_PauliString_mem_antiSites
public import Theorems.hex_0d.hex_d9.Thm_Lean4LPD_PauliString_mem_highSet
public import Theorems.hex_86.hex_17.Thm_Lean4LPD_PauliString_mem_support
public import Theorems.hex_b1.hex_d8.Thm_Lean4LPD_PauliString_oneLayer_cons
public import Theorems.hex_bb.hex_a1.Thm_Lean4LPD_PauliString_oneLayer_nil
public import Theorems.hex_5a.hex_0d.Thm_Lean4LPD_PauliString_pauliNorm_nonneg
public import Theorems.hex_bc.hex_8e.Thm_Lean4LPD_PauliString_pauliNorm_sq
public import Theorems.hex_d5.hex_74.Thm_Lean4LPD_PauliString_phaseMul_eq_phaseMul_iff
public import Theorems.hex_7a.hex_21.Thm_Lean4LPD_PauliString_phaseMul_eq_self_iff
public import Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
public import Theorems.hex_95.hex_9e.Thm_Lean4LPD_PauliString_phaseMul_x
public import Theorems.hex_30.hex_cb.Thm_Lean4LPD_PauliString_phaseMul_z
public import Theorems.hex_f8.hex_2b.Thm_Lean4LPD_PauliString_phaseMul_zero
public import Theorems.hex_66.hex_0c.Thm_Lean4LPD_PauliString_reachable_cons
public import Theorems.hex_bd.hex_72.Thm_Lean4LPD_PauliString_reachable_nil
public import Theorems.hex_0b.hex_1e.Thm_Lean4LPD_PauliString_restr_apply
public import Theorems.hex_6d.hex_d2.Thm_Lean4LPD_PauliString_restr_univ
public import Theorems.hex_c5.hex_cb.Thm_Lean4LPD_PauliString_self_mem_branch
public import Theorems.hex_02.hex_e5.Thm_Lean4LPD_PauliString_site_mul
public import Theorems.hex_48.hex_bd.Thm_Lean4LPD_PauliString_site_one
public import Theorems.hex_d3.hex_2c.Thm_Lean4LPD_PauliString_site_phaseMul
public import Theorems.hex_dd.hex_20.Thm_Lean4LPD_PauliString_stayAct_apply
public import Theorems.hex_0a.hex_72.Thm_Lean4LPD_PauliString_stayAct_zero
public import Theorems.hex_7d.hex_57.Thm_Lean4LPD_PauliString_support_phaseMul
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
public import Theorems.hex_52.hex_cb.Thm_Lean4LPD_betaOf_nonneg_for_chain
public import Theorems.hex_95.hex_f8.Thm_Lean4LPD_chainWeight_zero
public import Theorems.hex_31.hex_88.Thm_Lean4LPD_conj_negOnePow
public import Theorems.hex_7e.hex_2e.Thm_Lean4LPD_iPow_signPhase
public import Theorems.hex_06.hex_81.Thm_Lean4LPD_iPow_two
public import Theorems.hex_01.hex_70.Thm_Lean4LPD_negOnePow_mul_self
public import Theorems.hex_8c.hex_c0.Thm_Lean4LPD_negOnePow_one
public import Theorems.hex_ab.hex_8e.Thm_Lean4LPD_negOnePow_zero
public import Theorems.hex_c7.hex_60.Thm_Lean4LPD_norm_iPow
public import Theorems.hex_a3.hex_18.Thm_Lean4LPD_rungWeight_one
public import Theorems.hex_31.hex_9d.Thm_Lean4LPD_star_negOnePow
public import Theorems.hex_0a.hex_af.Thm_Lean4LPD_total_truncation_error_product_bound
attribute [local simp] Lean4LPD.PauliString.blockEnd_apply
attribute [local simp] Lean4LPD.PauliString.cls_fst
attribute [local simp] Lean4LPD.PauliString.cls_herm
attribute [local simp] Lean4LPD.PauliString.cls_snd
attribute [local simp] Lean4LPD.PauliString.coeffVec_apply
attribute [local simp] Lean4LPD.PauliString.cover_nil
attribute [local simp] Lean4LPD.PauliString.herm_x
attribute [local simp] Lean4LPD.PauliString.herm_z
attribute [local simp] Lean4LPD.PauliString.jumpAct_apply
attribute [local simp] Lean4LPD.PauliString.jumpAct_zero
attribute [local simp] Lean4LPD.PauliString.mem_antiLayer
attribute [local simp] Lean4LPD.PauliString.mem_antiSites
attribute [local simp] Lean4LPD.PauliString.mem_highSet
attribute [local simp] Lean4LPD.PauliString.mem_support
attribute [local simp] Lean4LPD.PauliString.oneLayer_cons
attribute [local simp] Lean4LPD.PauliString.oneLayer_nil
attribute [local simp] Lean4LPD.PauliString.pauliNorm_sq
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_phaseMul_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_self_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_phase
attribute [local simp] Lean4LPD.PauliString.phaseMul_x
attribute [local simp] Lean4LPD.PauliString.phaseMul_z
attribute [local simp] Lean4LPD.PauliString.phaseMul_zero
attribute [local simp] Lean4LPD.PauliString.reachable_cons
attribute [local simp] Lean4LPD.PauliString.reachable_nil
attribute [local simp] Lean4LPD.PauliString.restr_apply
attribute [local simp] Lean4LPD.PauliString.restr_univ
attribute [local simp] Lean4LPD.PauliString.self_mem_branch
attribute [local simp] Lean4LPD.PauliString.site_mul
attribute [local simp] Lean4LPD.PauliString.site_one
attribute [local simp] Lean4LPD.PauliString.site_phaseMul
attribute [local simp] Lean4LPD.PauliString.stayAct_apply
attribute [local simp] Lean4LPD.PauliString.stayAct_zero
attribute [local simp] Lean4LPD.PauliString.support_phaseMul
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
attribute [local simp] Lean4LPD.chainWeight_zero
attribute [local simp] Lean4LPD.conj_negOnePow
attribute [local simp] Lean4LPD.iPow_signPhase
attribute [local simp] Lean4LPD.iPow_two
attribute [local simp] Lean4LPD.negOnePow_mul_self
attribute [local simp] Lean4LPD.negOnePow_one
attribute [local simp] Lean4LPD.negOnePow_zero
attribute [local simp] Lean4LPD.norm_iPow
attribute [local simp] Lean4LPD.rungWeight_one
attribute [local simp] Lean4LPD.star_negOnePow


attribute [local simp] Lean4LPD.PauliString.layerBlockEnd_apply

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.PauliString
open Finset
variable {n : ℕ}
namespace Lean4LPD.PauliString
theorem _root_.solution
    (layers : ℕ → List (PauliString n × ℝ)) (Γ : ℕ)
    (O : Matrix (Bits n) (Bits n) ℂ) {ko kh m r : ℕ}
    (hΓ : 0 < Γ) (hkh : 2 ≤ kh) (hL : ∀ T, IsLayer kh ((layers T).map Prod.fst))
    (hherm : ∀ T, ∀ g ∈ layers T, IsSelfAdjoint g.1) {a α t : ℝ} (ha : 0 ≤ a)
    (hsin : ∀ T, ∀ g ∈ layers T, |Real.sin g.2| ≤ a)
    (hα : 0 < α) (ht : 0 ≤ t) (haA : a ≤ α * t / (r : ℝ))
    (hB : 4 * Real.exp 1 * betaOf (kh - 1 : ℕ) ((ko : ℝ) / (kh - 1 : ℕ)) a ≤ 1)
    (hadm : Admissible (r : ℝ) (m : ℝ) (Γ : ℝ)) (hm : 1 ≤ m) (hr : 5 ≤ r)
    (hloc : ∀ p : PauliIndex n, ko < wt p → coeff O p = 0) :
    pauliNorm (((layerBlockEnd layers Γ) ^ r) O -
        layerStepTraj layers Γ (rungWeight ko kh (m + 1)) O r) ≤
      decayBase (Γ : ℝ) (kh : ℝ) α t ^ (m + 1) *
        (Real.exp 1 * ((m : ℝ) + 1)) ^ ((ko : ℝ) / (kh - 1 : ℕ)) * pauliNorm O := by
  have hkh1 : (0 : ℝ) < (kh - 1 : ℕ) := by exact_mod_cast (by omega : 0 < kh - 1)
  have hc : 0 ≤ (ko : ℝ) / (kh - 1 : ℕ) := div_nonneg (Nat.cast_nonneg _) hkh1.le
  have hb0 := betaOf_nonneg_for_chain hkh1 hc ha
  have hB0 : 0 ≤ 4 * Real.exp 1 * betaOf (kh - 1 : ℕ) ((ko : ℝ) / (kh - 1 : ℕ)) a := by
    positivity
  have he := Real.add_one_le_exp (1 : ℝ)
  have hb : betaOf (kh - 1 : ℕ) ((ko : ℝ) / (kh - 1 : ℕ)) a ≤ 1 / 2 := by
    nlinarith [mul_nonneg hb0 (show 0 ≤ 4 * Real.exp 1 - 2 by linarith)]
  have hstep := pauliNorm_layerStep_error_le_cZero layers Γ O hΓ hkh hL hherm ha hsin hb
    (mul_nonneg hα.le ht) (by omega : 1 ≤ r) haA hloc (m := m)
  have h := total_truncation_error_product_bound
    (a := α) (t := t) (by simpa only [mul_assoc] using hstep) hadm
    (by exact_mod_cast hm) (by exact_mod_cast hr) hB0 hB hkh1 hc hα ht (pauliNorm_nonneg O)
  have hcast : ((kh - 1 : ℕ) : ℝ) + 1 = (kh : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ kh)
  simpa only [hcast] using h
end Lean4LPD.PauliString
