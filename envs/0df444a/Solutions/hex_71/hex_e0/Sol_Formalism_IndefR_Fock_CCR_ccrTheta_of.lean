-- Prove2me | solution 1 for Formalism.IndefR.Fock.CCR.ccrTheta_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:16.762134+00:00
-- url     : https://prove2.me/submissions/656dacfc-e8b9-4082-b7c9-9b2936b09e2f

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Theorems.hex_4e.hex_8b.Thm_Formalism_IndefR_Fock_CCR_realPlace_imaginaryGenerator_re_eq_zero
import Theorems.hex_4d.hex_25.Thm_Formalism_IndefR_Fock_CCR_fockScale_sq
import Theorems.hex_75.hex_3e.Thm_Formalism_IndefR_Fock_CCR_fockScale_pos
import Theorems.hex_5c.hex_26.Thm_Formalism_IndefR_Fock_CCR_theta_zero
import Theorems.hex_db.hex_09.Thm_Formalism_IndefR_Fock_CCR_theta_smul
import Theorems.hex_17.hex_ff.Thm_Formalism_IndefR_Fock_CCR_theta_add
import Theorems.hex_80.hex_f3.Thm_Formalism_IndefR_Fock_CCR_theta_function_linear_combination
import Theorems.hex_38.hex_c9.Thm_Formalism_IndefR_Fock_CCR_aPlusAll_eq
import Theorems.hex_2d.hex_5a.Thm_Formalism_IndefR_Fock_CCR_aMinusAll_eq
import Theorems.hex_79.hex_07.Thm_Formalism_IndefR_Fock_CCR_derived_action_linear_combination
import Theorems.hex_21.hex_ee.Thm_Formalism_IndefR_Fock_CCR_comm_at
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_bf.Thm_Formalism_L2_Theta_xi_zero_im_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
open Classical
namespace Formalism.IndefR.Fock.CCR
theorem _root_.solution (hUB : UnitBracket) (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) : CCRTheta D := by
  intro hLine ψ θ S T sS sT BS BT pS pT hP
  have hstd := hP.std
  have hinf := hP.inf
  have hTh : ∀ (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) {g : WO S T → ℂ},
      IsThetaFunO ψ S T g → IsThetaFunO ψ S T (dRho (heisO ψ S T) θ τ z g) :=
    fun τ z g hg => (hT ψ θ hstd hinf hLine S T τ z g hg).1
  have keyEq : ∀ (τ : D.what₂.Tau) (z w : Matrix (Fin T.rank) (Fin S.rank) ℂ) {g : WO S T → ℂ},
      IsThetaFunO ψ S T g → ∀ x, dRho (heisO ψ S T) θ τ z (dRho (heisO ψ S T) θ τ w g) x =
        dRho (heisO ψ S T) θ τ w (dRho (heisO ψ S T) θ τ z g) x +
          (-(2 * Real.pi : ℂ) * Complex.I * (eM (gramAt D S τ) (gramAt D T τ) (tauE D τ D.host.xi0) z w : ℂ)) * g x := by
    intro τ z w g hg x
    have h := comm_at hC hstd hinf hLine τ τ z w hg x
    rw [if_pos rfl] at h
    linear_combination h
  have keyNe : ∀ (τ τ' : D.what₂.Tau) (z w : Matrix (Fin T.rank) (Fin S.rank) ℂ) {g : WO S T → ℂ}, τ ≠ τ' →
      IsThetaFunO ψ S T g → ∀ x, dRho (heisO ψ S T) θ τ z (dRho (heisO ψ S T) θ τ' w g) x =
        dRho (heisO ψ S T) θ τ' w (dRho (heisO ψ S T) θ τ z g) x := by
    intro τ τ' z w g hne hg x
    have h := comm_at hC hstd hinf hLine τ τ' z w hg x
    rw [if_neg hne] at h
    linear_combination h
  have hα2 : ∀ τ : D.what₂.Tau, (fockScale D τ : ℂ)⁻¹ * (fockScale D τ : ℂ)⁻¹ *
      (8 * (Real.pi : ℂ) * ((tauE D τ D.host.xi0).im : ℂ)) = 1 := by
    intro τ
    have hs0 : (fockScale D τ : ℂ) ≠ 0 := by exact_mod_cast (fockScale_pos D τ).ne'
    have hs : (8 * (Real.pi : ℂ) * ((tauE D τ D.host.xi0).im : ℂ)) = (fockScale D τ : ℂ) ^ 2 := by
      have := fockScale_sq D τ
      exact_mod_cast this.symm
    rw [hs]
    field_simp
  have hUBτ := fun τ : D.what₂.Tau => hUB T.rank S.rank (pS τ) (pT τ) (gramAt D S τ) (sS τ) (BS τ)
    (gramAt D T τ) (sT τ) (BT τ) (tauE D τ D.host.xi0) (hP.onbS τ) (hP.onbT τ) (realPlace_imaginaryGenerator_re_eq_zero D τ)
    (Formalism.L2.Theta.xi_zero_im_pos D τ)
  refine ⟨theta_zero ψ S T, fun f g hf hg => theta_add hf hg, fun c f hf => theta_smul hf c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨τ, i, c⟩ f hf
    show IsThetaFunO ψ S T _
    rw [aPlusAll_eq]
    exact theta_function_linear_combination (hTh _ _ hf) (hTh _ _ hf) _ _
  · rintro ⟨τ, i, c⟩ f hf
    show IsThetaFunO ψ S T _
    rw [aMinusAll_eq]
    exact theta_function_linear_combination (hTh _ _ hf) (hTh _ _ hf) _ _
  · rintro ⟨τ, i, c⟩ e f g hf hg
    obtain ⟨-, -, h3⟩ := hL ψ θ hstd hinf hLine S T τ
    simp only [aPlusAll_eq]
    rw [h3 _ e f g hf hg, h3 _ e f g hf hg]
    module
  · rintro ⟨τ, i, c⟩ e f g hf hg
    obtain ⟨-, -, h3⟩ := hL ψ θ hstd hinf hLine S T τ
    simp only [aMinusAll_eq]
    rw [h3 _ e f g hf hg, h3 _ e f g hf hg]
    module
  · rintro ⟨τ, i, c⟩ ⟨τ', i', c'⟩ f hf
    simp only [aPlusAll_eq]
    rw [derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf), derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf),
      derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf), derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf)]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hτ : τ = τ'
    · subst hτ
      have hb := (hUBτ τ).2.2 (unitMap (BS τ) (BT τ) i c) (unitMap (BS τ) (BT τ) i' c')
      unfold brkPP at hb
      have k1 := keyEq τ (unitMap (BS τ) (BT τ) i c) (unitMap (BS τ) (BT τ) i' c') hf x
      have k2 := keyEq τ (unitMap (BS τ) (BT τ) i c) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) hf x
      have k3 := keyEq τ (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (unitMap (BS τ) (BT τ) i' c') hf x
      have k4 := keyEq τ (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) hf x
      linear_combination (((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹)) * k1 + (((fockScale D τ : ℂ)⁻¹) * (-((fockScale D τ : ℂ)⁻¹) * Complex.I)) * k2 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * ((fockScale D τ : ℂ)⁻¹)) * k3 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * (-((fockScale D τ : ℂ)⁻¹) * Complex.I)) * k4 +
        (((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹) * (-(2 * (Real.pi : ℂ)) * Complex.I) * f x) * hb + (((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹) * (-(2 * (Real.pi : ℂ)) * Complex.I) * f x * (eM (gramAt D S τ) (gramAt D T τ) (tauE D τ D.host.xi0) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) : ℂ)) * Complex.I_mul_I
    ·
      have k1 := keyNe τ τ' (unitMap (BS τ) (BT τ) i c) (unitMap (BS τ') (BT τ') i' c') hτ hf x
      have k2 := keyNe τ τ' (unitMap (BS τ) (BT τ) i c) (cplxO (sS τ') (sT τ') (unitMap (BS τ') (BT τ') i' c')) hτ hf x
      have k3 := keyNe τ τ' (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (unitMap (BS τ') (BT τ') i' c') hτ hf x
      have k4 := keyNe τ τ' (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ') (sT τ') (unitMap (BS τ') (BT τ') i' c')) hτ hf x
      linear_combination (((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ' : ℂ)⁻¹)) * k1 + (((fockScale D τ : ℂ)⁻¹) * (-((fockScale D τ' : ℂ)⁻¹) * Complex.I)) * k2 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * ((fockScale D τ' : ℂ)⁻¹)) * k3 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * (-((fockScale D τ' : ℂ)⁻¹) * Complex.I)) * k4
  · rintro ⟨τ, i, c⟩ ⟨τ', i', c'⟩ f hf
    simp only [aPlusAll_eq, aMinusAll_eq]
    rw [derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf), derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf),
      derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf), derived_action_linear_combination hL hstd hinf hLine _ _ (hTh _ _ hf) (hTh _ _ hf)]
    by_cases hτ : τ = τ'
    · subst hτ
      by_cases hic : i = i' ∧ c = c'
      · rw [if_pos (by rw [hic.1, hic.2])]
        funext x
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hb := (hUBτ τ).2.1 i c i' c'
        rw [if_pos hic] at hb
        unfold brk at hb
        have k1 := keyEq τ (unitMap (BS τ) (BT τ) i c) (unitMap (BS τ) (BT τ) i' c') hf x
        have k2 := keyEq τ (unitMap (BS τ) (BT τ) i c) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) hf x
        have k3 := keyEq τ (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (unitMap (BS τ) (BT τ) i' c') hf x
        have k4 := keyEq τ (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) hf x
        linear_combination (-((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹)) * k1 + (-((fockScale D τ : ℂ)⁻¹) * (-((fockScale D τ : ℂ)⁻¹) * Complex.I)) * k2 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * ((fockScale D τ : ℂ)⁻¹)) * k3 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * (-((fockScale D τ : ℂ)⁻¹) * Complex.I)) * k4 +
          (-(-(2 * (Real.pi : ℂ)) * Complex.I) * f x * ((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹)) * hb +
          ((-(2 * (Real.pi : ℂ)) * Complex.I) * f x * ((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹) * (eM (gramAt D S τ) (gramAt D T τ) (tauE D τ D.host.xi0) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) : ℂ) - 8 * (Real.pi : ℂ) * ((tauE D τ D.host.xi0).im : ℂ) * ((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹) * f x) * Complex.I_mul_I +
          f x * hα2 τ
      · rw [if_neg (fun h => hic (by simp only [Prod.mk.injEq] at h; exact ⟨h.2.1, h.2.2⟩))]
        funext x
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hb := (hUBτ τ).2.1 i c i' c'
        rw [if_neg hic] at hb
        unfold brk at hb
        have k1 := keyEq τ (unitMap (BS τ) (BT τ) i c) (unitMap (BS τ) (BT τ) i' c') hf x
        have k2 := keyEq τ (unitMap (BS τ) (BT τ) i c) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) hf x
        have k3 := keyEq τ (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (unitMap (BS τ) (BT τ) i' c') hf x
        have k4 := keyEq τ (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) hf x
        linear_combination (-((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹)) * k1 + (-((fockScale D τ : ℂ)⁻¹) * (-((fockScale D τ : ℂ)⁻¹) * Complex.I)) * k2 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * ((fockScale D τ : ℂ)⁻¹)) * k3 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * (-((fockScale D τ : ℂ)⁻¹) * Complex.I)) * k4 +
          (-(-(2 * (Real.pi : ℂ)) * Complex.I) * f x * ((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹)) * hb + ((-(2 * (Real.pi : ℂ)) * Complex.I) * f x * ((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ : ℂ)⁻¹) * (eM (gramAt D S τ) (gramAt D T τ) (tauE D τ D.host.xi0) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i' c')) : ℂ)) * Complex.I_mul_I
    · rw [if_neg (fun h => hτ (congrArg Prod.fst h))]
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have k1 := keyNe τ τ' (unitMap (BS τ) (BT τ) i c) (unitMap (BS τ') (BT τ') i' c') hτ hf x
      have k2 := keyNe τ τ' (unitMap (BS τ) (BT τ) i c) (cplxO (sS τ') (sT τ') (unitMap (BS τ') (BT τ') i' c')) hτ hf x
      have k3 := keyNe τ τ' (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (unitMap (BS τ') (BT τ') i' c') hτ hf x
      have k4 := keyNe τ τ' (cplxO (sS τ) (sT τ) (unitMap (BS τ) (BT τ) i c)) (cplxO (sS τ') (sT τ') (unitMap (BS τ') (BT τ') i' c')) hτ hf x
      linear_combination (-((fockScale D τ : ℂ)⁻¹) * ((fockScale D τ' : ℂ)⁻¹)) * k1 + (-((fockScale D τ : ℂ)⁻¹) * (-((fockScale D τ' : ℂ)⁻¹) * Complex.I)) * k2 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * ((fockScale D τ' : ℂ)⁻¹)) * k3 + ((-((fockScale D τ : ℂ)⁻¹) * Complex.I) * (-((fockScale D τ' : ℂ)⁻¹) * Complex.I)) * k4
end Formalism.IndefR.Fock.CCR
