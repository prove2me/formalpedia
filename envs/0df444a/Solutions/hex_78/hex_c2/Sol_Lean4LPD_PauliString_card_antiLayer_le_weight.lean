-- Prove2me | solution 1 for Lean4LPD.PauliString.card_antiLayer_le_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:39:12.344301+00:00
-- url     : https://prove2.me/submissions/64d988ca-58b6-4175-a754-adad290c5737

module
public import Definitions.hex_3b.hex_e2.Def_LeanPool_LowWeightPauliDynamics_Pauli_Flow
public import Definitions.hex_f0.hex_10.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerWitness
public import Definitions.hex_8d.hex_81.Def_LeanPool_LowWeightPauliDynamics_Schur
public import Definitions.hex_30.hex_e1.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerFlow
public import Theorems.hex_dd.hex_20.Thm_Lean4LPD_PauliString_stayAct_apply
public import Theorems.hex_b8.hex_6a.Thm_Lean4LPD_PauliString_jumpAct_apply
public import Theorems.hex_0a.hex_72.Thm_Lean4LPD_PauliString_stayAct_zero
public import Theorems.hex_95.hex_7f.Thm_Lean4LPD_PauliString_jumpAct_zero
public import Theorems.hex_14.hex_e6.Thm_Lean4LPD_PauliString_mem_antiLayer
public import Theorems.hex_1c.hex_06.Thm_Lean4LPD_PauliString_IsLayer_disjoint_of_mem
public import Theorems.hex_57.hex_b3.Thm_Lean4LPD_PauliString_antiSites_subset_inter
public import Theorems.hex_89.hex_47.Thm_Lean4LPD_PauliString_cls_fst
public import Theorems.hex_6b.hex_cd.Thm_Lean4LPD_PauliString_cls_herm
public import Theorems.hex_de.hex_c4.Thm_Lean4LPD_PauliString_cls_snd
public import Theorems.hex_75.hex_50.Thm_Lean4LPD_PauliString_coeffVec_apply
public import Theorems.hex_0f.hex_3d.Thm_Lean4LPD_PauliString_cover_nil
public import Theorems.hex_40.hex_ed.Thm_Lean4LPD_PauliString_herm_x
public import Theorems.hex_11.hex_9d.Thm_Lean4LPD_PauliString_herm_z
public import Theorems.hex_78.hex_ad.Thm_Lean4LPD_PauliString_mem_antiSites
public import Theorems.hex_0d.hex_d9.Thm_Lean4LPD_PauliString_mem_highSet
public import Theorems.hex_86.hex_17.Thm_Lean4LPD_PauliString_mem_support
public import Theorems.hex_b1.hex_d8.Thm_Lean4LPD_PauliString_oneLayer_cons
public import Theorems.hex_bb.hex_a1.Thm_Lean4LPD_PauliString_oneLayer_nil
public import Theorems.hex_77.hex_92.Thm_Lean4LPD_PauliString_one_le_card_antiSites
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
public import Theorems.hex_7d.hex_57.Thm_Lean4LPD_PauliString_support_phaseMul
public import Theorems.hex_e7.hex_17.Thm_Lean4LPD_PauliString_sympForm_mul_self_right
public import Theorems.hex_00.hex_49.Thm_Lean4LPD_PauliString_sympForm_phaseMul_left
public import Theorems.hex_00.hex_88.Thm_Lean4LPD_PauliString_sympForm_phaseMul_right
public import Theorems.hex_5b.hex_6a.Thm_Lean4LPD_PauliString_sympForm_self
public import Theorems.hex_39.hex_d3.Thm_Lean4LPD_PauliString_toMatrix_one
public import Theorems.hex_7a.hex_91.Thm_Lean4LPD_PauliString_toMatrix_phaseMul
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
attribute [local simp] Lean4LPD.PauliString.cover_nil
attribute [local simp] Lean4LPD.PauliString.herm_x
attribute [local simp] Lean4LPD.PauliString.herm_z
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
attribute [local simp] Lean4LPD.PauliString.support_phaseMul
attribute [local simp] Lean4LPD.PauliString.sympForm_mul_self_right
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_left
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_right
attribute [local simp] Lean4LPD.PauliString.sympForm_self
attribute [local simp] Lean4LPD.PauliString.toMatrix_one
attribute [local simp] Lean4LPD.PauliString.toMatrix_phaseMul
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


attribute [local simp] Lean4LPD.PauliString.stayAct_apply
attribute [local simp] Lean4LPD.PauliString.jumpAct_apply
attribute [local simp] Lean4LPD.PauliString.stayAct_zero
attribute [local simp] Lean4LPD.PauliString.jumpAct_zero
attribute [local simp] Lean4LPD.PauliString.mem_antiLayer

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.PauliString
open Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}
namespace Lean4LPD.PauliString
theorem _root_.solution (L : List (PauliString n)) {kh : ℕ}
    (hL : IsLayer kh L) (p : PauliIndex n) : (antiLayer L p).card ≤ wt p := by
  have hdisj : ∀ G ∈ antiLayer L p, ∀ H ∈ antiLayer L p, G ≠ H →
      Disjoint (antiSites G (herm p)) (antiSites H (herm p)) := by
    intro G hG H hH hne
    apply Finset.disjoint_of_subset_left
      ((antiSites_subset_inter G (herm p)).trans Finset.inter_subset_left)
    apply Finset.disjoint_of_subset_right
      ((antiSites_subset_inter H (herm p)).trans Finset.inter_subset_left)
    exact hL.disjoint_of_mem (mem_antiLayer L p G |>.1 hG).1
      (mem_antiLayer L p H |>.1 hH).1 hne
  have hsub : (antiLayer L p).biUnion (fun G => antiSites G (herm p)) ⊆ support (herm p) := by
    intro i hi
    obtain ⟨G, _, hiG⟩ := Finset.mem_biUnion.1 hi
    exact ((antiSites_subset_inter G (herm p)).trans Finset.inter_subset_right) hiG
  calc (antiLayer L p).card
      = ∑ _G ∈ antiLayer L p, 1 := by simp
    _ ≤ ∑ G ∈ antiLayer L p, (antiSites G (herm p)).card := by
        apply Finset.sum_le_sum
        intro G hG
        exact one_le_card_antiSites (mem_antiLayer L p G |>.1 hG).2
    _ = ((antiLayer L p).biUnion (fun G => antiSites G (herm p))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ wt p := Finset.card_le_card hsub
end Lean4LPD.PauliString
