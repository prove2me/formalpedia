-- Prove2me | solution 1 for Formalism.L2.Col.twAn_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:38:02.569632+00:00
-- url     : https://prove2.me/submissions/c539caaa-f1d5-43f5-9d0c-2701a2e73792

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_e2.hex_77.Thm_Formalism_L2_Col_unipotentExtension_freeCoord
import Theorems.hex_95.hex_19.Thm_Formalism_L2_Col_xx1_add_sub_xx1_single_eq_dite
import Theorems.hex_77.hex_af.Thm_Formalism_L2_Col_twAn_chArg_term
import Theorems.hex_34.hex_28.Thm_Formalism_L2_Col_twAn_deep_abs
import Theorems.hex_d4.hex_5b.Thm_Formalism_L2_Col_twAn_omPhi_supp
import Theorems.hex_8c.hex_5d.Thm_Formalism_L2_Col_twAn_qpow_int
import Theorems.hex_e4.hex_7a.Thm_Formalism_L2_Col_twAn_qpow_mul
import Theorems.hex_3e.hex_cf.Thm_Formalism_L2_Col_twAn_omPhi_congr
import Theorems.hex_cb.hex_43.Thm_Formalism_L2_Col_twAn_zero_int
import Theorems.hex_37.hex_37.Thm_Formalism_L2_Col_twAn_dvd_of_div
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_7c.hex_39.Thm_Formalism_L2_Col_ciIntAt_intCast
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Col_ciIntAt_neg
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1) (hc : cst.Ok)
    (hA : ∀ i, i < m2 → i + 1 ≤ cst.A) (hB : ∀ i, i < m2 → i + 1 ≤ cst.B)
    (hD : ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → i + 1 ≤ cst.D P)
    (hqK : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → (qOf P.1 : X.K) ≠ 0) :
    ∀ A' B', cst.A ≤ A' → cst.B ≤ B' → ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs →
      ∀ (hal : AutY X R i) (hbe : AutY X R (i + 1)), TwBdd (Pr := Pr) i P.1 hal → TwBdd (Pr := Pr) (i + 1) P.1 hbe →
        E1at Ch sel mu { cst with A := A', B := B' } i P hal hbe = E1at Ch sel mu cst i P hal hbe := by
  intro A' B' hA' hB' i hi P hP hal hbe hba hbb
  funext xj
  obtain ⟨hq, hu⟩ := hd P hP
  have hq0 : (qOf P.1 : X.E) ≠ 0 := by exact_mod_cast hq.ne_zero
  let G : (Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) → X.E) → X.K := fun t =>
    omPhi Ch sel mu cst i P hal hbe (Loc.xx1 xj t) * cst.psi P (-Loc.chArg (Loc.xx1 xj t))
  have hvan : ∀ A, i + 1 ≤ A → ∀ k : Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) → ℕ, (∃ f, ¬ qOf P.1 ∣ k f) →
      G (fun f => twAnPhi (qOf P.1) (A + 1) (k f)) = 0 := by
    intro A hA0 k ⟨f, hf⟩
    by_contra hG
    have hΦ := left_ne_zero_of_mul hG
    have hs := twAn_omPhi_supp P hP hal hbe hba hbb _ hΦ f.1.2 f.1.1
    rw [unipotentExtension_freeCoord] at hs
    have h2 := twAn_qpow_mul hA0 hs
    have e : (qOf P.1 : X.E) ^ A * twAnPhi (qOf P.1) (A + 1) (k f) = (k f : X.E) / (qOf P.1 : X.E) := by
      unfold twAnPhi
      rw [pow_succ, mul_div_assoc']
      exact mul_div_mul_left _ _ (pow_ne_zero A hq0)
    rw [e] at h2
    exact hf (twAn_dvd_of_div hq (k f) h2)
  have hinv : ∀ A B, i + 1 ≤ B → ∀ a b : Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) → ℕ,
      G (fun f => twAnPhi (qOf P.1) A (a f + (qOf P.1) ^ (A + B) * b f)) = G (fun f => twAnPhi (qOf P.1) A (a f)) := by
    intro A B hB0 a b
    set t : Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) → X.E := fun f => twAnPhi (qOf P.1) A (a f) with ht
    set δ : Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) → X.E := fun f => (qOf P.1 : X.E) ^ B * (b f : X.E) with hδ
    have htd : (fun f => twAnPhi (E := X.E) (qOf P.1) A (a f + (qOf P.1) ^ (A + B) * b f)) = t + δ := by
      funext f
      simp only [ht, hδ, Pi.add_apply, twAnPhi]
      push_cast
      rw [pow_add, add_div, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hq0)]
    have hδint : ∀ f, IntAt P.1 (((qOf P.1 : X.E) ^ (i + 1))⁻¹ * δ f) := fun f => by
      have e : ((qOf P.1 : X.E) ^ (i + 1))⁻¹ * δ f = (qOf P.1 : X.E) ^ (B - (i + 1)) * (b f : X.E) := by
        simp only [hδ]
        have : (qOf P.1 : X.E) ^ B = (qOf P.1 : X.E) ^ (B - (i + 1)) * (qOf P.1 : X.E) ^ (i + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hB0]
        rw [this]
        field_simp
      rw [e]
      exact (twAn_qpow_int P.1 _).mul (by exact_mod_cast ciIntAt_intCast (P := P.1) (b f : ℤ))
    rw [htd]
    have hΦ : omPhi Ch sel mu cst i P hal hbe (Loc.xx1 xj (t + δ)) = omPhi Ch sel mu cst i P hal hbe (Loc.xx1 xj t) := by
      apply twAn_omPhi_congr P hP hq (by omega) hal hbe hba hbb (le_refl (i + 1))
      intro s l
      rw [xx1_add_sub_xx1_single_eq_dite]
      split_ifs with hf
      · exact hδint _
      · rw [mul_zero]
        exact twAn_zero_int P.1
    show omPhi Ch sel mu cst i P hal hbe (Loc.xx1 xj (t + δ)) * cst.psi P (-Loc.chArg (Loc.xx1 xj (t + δ))) =
      omPhi Ch sel mu cst i P hal hbe (Loc.xx1 xj t) * cst.psi P (-Loc.chArg (Loc.xx1 xj t))
    rw [hΦ]
    by_cases h0 : omPhi Ch sel mu cst i P hal hbe (Loc.xx1 xj t) = 0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    have hsupp := twAn_omPhi_supp P hP hal hbe hba hbb _ h0
    have hDi := hD i hi P hP

    have hdiff : IntAt P.1 (Loc.chArg (Loc.xx1 xj (t + δ)) - Loc.chArg (Loc.xx1 xj t)) := by
      unfold Loc.chArg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_induction _ (IntAt P.1) (fun _ _ ha hb => ha.add hb) (twAn_zero_int P.1) fun j _ => ?_
      rw [twAn_chArg_term, twAn_chArg_term]
      split_ifs with hj
      · rw [xx1_add_sub_xx1_single_eq_dite]
        split_ifs with hf
        · exact (twAn_qpow_int P.1 B).mul (by exact_mod_cast ciIntAt_intCast (P := P.1) (b _ : ℤ))
        · exact twAn_zero_int P.1
      · rw [sub_self]
        exact twAn_zero_int P.1
    have hcD : IntAt P.1 ((qOf P.1 : X.E) ^ cst.D P * Loc.chArg (Loc.xx1 xj t)) := by
      unfold Loc.chArg
      rw [Finset.mul_sum]
      refine Finset.sum_induction _ (IntAt P.1) (fun _ _ ha hb => ha.add hb) (twAn_zero_int P.1) fun j _ => ?_
      rw [twAn_chArg_term]
      split_ifs with hj
      · exact twAn_qpow_mul hDi (hsupp _ _)
      · rw [mul_zero]
        exact twAn_zero_int P.1
    have e : -Loc.chArg (Loc.xx1 xj (t + δ)) = -Loc.chArg (Loc.xx1 xj t) + -(Loc.chArg (Loc.xx1 xj (t + δ)) - Loc.chArg (Loc.xx1 xj t)) := by
      ring
    rw [e, hc.psi_add P _ _ (by rw [mul_neg]; exact ciIntAt_neg hcD)
      (by rw [mul_neg]; exact ciIntAt_neg ((twAn_qpow_int P.1 _).mul hdiff)),
      hc.psi_int P _ (ciIntAt_neg hdiff), mul_one]
  have H := twAn_deep_abs (ι := Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1))) hq0 (hqK P hP) G hvan hinv
    (hA i hi) (hB i hi) hA' hB'
  unfold E1at Loc.E1
  exact H
end Formalism.L2.Col
