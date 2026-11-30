-- Prove2me | solution 1 for GlobalTheory.ScalRight.cell_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:03:09.493003+00:00
-- url     : https://prove2.me/submissions/f6521ab5-b75b-4c9c-8fec-fd24330bf9f9

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
import Theorems.hex_f2.hex_e3.Thm_GlobalTheory_ScalRight_det_scalar_gl
import Theorems.hex_f8.hex_dc.Thm_GlobalTheory_ScalRight_scalar_mem_parab
import Theorems.hex_fd.hex_bb.Thm_GlobalTheory_ScalRight_leviProj_eq_scalar
import Theorems.hex_1d.hex_aa.Thm_GlobalTheory_ScalRight_relInd_eq_smul
import Theorems.hex_31.hex_e7.Thm_GlobalTheory_ScalRight_relJac_eq_smul
import Theorems.hex_e4.hex_b4.Thm_GlobalTheory_ScalRight_extTensor_detRep_eq
import Theorems.hex_9b.hex_b4.Thm_GlobalTheory_ScalRight_modExp_bool_true
import Theorems.hex_44.hex_b9.Thm_GlobalTheory_ScalRight_modExp_bool_false
import Theorems.hex_13.hex_c5.Thm_GlobalTheory_ScalRight_absPow_zero_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply
import Theorems.hex_6d.hex_79.Thm_GlobalTheory_SmGL_relEmb_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight
namespace GlobalTheory.ScalRight
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (m : Type) [Fintype m] [DecidableEq m] (ϖ : kˣ) (B : SizeMatrix (Two (Fin u) (Fin v)) (Two m (Fin 1))) (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin u) (Fin v) i) (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two m (Fin 1) j), cellFunctor f g ((extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom) (leviTwo k m (Fin 1) (1, GeneralLinearGroup.scalar (Fin 1) ϖ)) = (if B.1 false true = 1 then (((χ₁ * absPow k (((u : ℂ) - 1) / 2)) ϖ : ℂˣ) : ℂ) else (((χ₂ * absPow k (((v : ℂ) - 1) / 2)) ϖ : ℂˣ) : ℂ)) • LinearMap.id := by
  intro k _ _ _ _ χ₁ χ₂ u v m _ _ ϖ B f g
  let s : Bool → kˣ := fun j => cond j ϖ 1
  have hZ : ∀ j, (leviTwo k m (Fin 1) (1, GeneralLinearGroup.scalar (Fin 1) ϖ)) j =
      GeneralLinearGroup.scalar (Two m (Fin 1) j) (s j) := by
    intro j
    cases j
    · exact (map_one (GeneralLinearGroup.scalar (n := m) (R := k))).symm
    · rfl
  have hmem : leviTwo k m (Fin 1) (1, GeneralLinearGroup.scalar (Fin 1) ϖ) ∈ relParab k g := by
    intro j _
    rw [hZ j]
    exact scalar_mem_parab _ _
  have hc : ∀ x : Levi k (Two m (Fin 1)), x * leviTwo k m (Fin 1) (1, GeneralLinearGroup.scalar (Fin 1) ϖ) =
      leviTwo k m (Fin 1) (1, GeneralLinearGroup.scalar (Fin 1) ϖ) * x := by
    intro x
    funext j
    rw [Pi.mul_apply, Pi.mul_apply, hZ j]
    exact (GeneralLinearGroup.scalar_commute _ _).symm
  have hP : relProj k g ⟨_, hmem⟩ = fun j i => GeneralLinearGroup.scalar (Fin (B.1 i j)) (s j) := by
    funext j
    exact leviProj_eq_scalar (g j) (s j) _ (hZ j)
  refine relInd_eq_smul g _ _ hmem hc _ ?_
  rw [hP]
  have hdet : ∀ i, GeneralLinearGroup.det (relEmb k f (fun i j => GeneralLinearGroup.scalar (Fin (B.1 i j)) (s j)) i) =
      ϖ ^ B.1 i true := by
    intro i
    rw [relEmb_apply, det_leviEmb, Fintype.prod_bool]
    show GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin (B.1 i true)) ϖ) *
      GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin (B.1 i false)) 1) = _
    rw [det_scalar_gl, det_scalar_gl, one_pow, mul_one, Fintype.card_fin]
  have hJ := relJac_eq_smul (k := k) f ((extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom)
    (fun i j => GeneralLinearGroup.scalar (Fin (B.1 i j)) (s j))
    ((χ₁ (ϖ ^ B.1 false true) : ℂ) * (χ₂ (ϖ ^ B.1 true true) : ℂ))
    (by
      rw [MonoidHom.comp_apply, extTensor_detRep_eq]
      show ((χ₁ (GeneralLinearGroup.det (relEmb k f _ false)) : ℂ) *
        (χ₂ (GeneralLinearGroup.det (relEmb k f _ true)) : ℂ)) • LinearMap.id = _
      rw [hdet, hdet])
  show _ • relJac f _ (fun i j => GeneralLinearGroup.scalar (Fin (B.1 i j)) (s j)) = _
  rw [hJ, smul_smul]
  congr 1
  clear hJ hP hc hmem hZ hdet
  simp only [relDeltaHalf_apply, deltaHalf_apply, det_scalar_gl, Fintype.card_fin, Fintype.prod_bool]
  simp only [s, cond_true, cond_false, one_pow, map_one, modExp_bool_true, modExp_bool_false, one_mul, mul_one]
  have hcol : B.1 false true + B.1 true true = 1 := by
    have := B.2.2 true
    simpa [Fintype.sum_bool, add_comm] using this
  have hu : B.1 false false + B.1 false true = u := by
    have := B.2.1 false
    simpa [Fintype.sum_bool, add_comm] using this
  have hv : B.1 true false + B.1 true true = v := by
    have := B.2.1 true
    simpa [Fintype.sum_bool, add_comm] using this
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ : (B.1 false true = 1 ∧ B.1 true true = 0) ∨ (B.1 false true = 0 ∧ B.1 true true = 1) := by
    omega
  · rw [if_pos h1]
    rw [h1, h2]
    have hu' : ((u : ℂ) - 1) = (B.1 false false : ℂ) := by
      have e : (u : ℂ) = (B.1 false false : ℂ) + 1 := by exact_mod_cast (by omega : u = B.1 false false + 1)
      rw [e]; ring
    simp only [pow_zero, pow_one, map_one, one_mul, mul_one, Nat.cast_zero, Int.cast_zero, neg_zero, zero_div,
      absPow_zero_apply, Units.val_one, inv_one]
    rw [hu']
    push_cast
    simp only [Units.val_mul, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, val_absPow, neg_div, Complex.cpow_neg, inv_inv]
    ring
  · rw [if_neg (by omega)]
    rw [h1, h2]
    have hv' : ((v : ℂ) - 1) = (B.1 true false : ℂ) := by
      have e : (v : ℂ) = (B.1 true false : ℂ) + 1 := by exact_mod_cast (by omega : v = B.1 true false + 1)
      rw [e]; ring
    simp only [pow_zero, pow_one, map_one, one_mul, mul_one, Nat.cast_zero, Int.cast_zero, neg_zero, zero_div,
      absPow_zero_apply, Units.val_one, inv_one]
    rw [hv']
    push_cast
    simp only [Units.val_mul, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, val_absPow, neg_div, Complex.cpow_neg, inv_inv]
    ring
end GlobalTheory.ScalRight
