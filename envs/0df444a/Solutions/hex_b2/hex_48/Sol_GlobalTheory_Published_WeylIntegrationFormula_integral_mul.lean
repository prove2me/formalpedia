-- Prove2me | solution 1 for GlobalTheory.Published.WeylIntegrationFormula.integral_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:37:00.553111+00:00
-- url     : https://prove2.me/submissions/49fa7e19-b88d-4ce7-b9d9-d26138c1dd50

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_f9.hex_a1.Thm_GlobalTheory_HCChar_weylDisc_ne_zero_iff
import Theorems.hex_2c.hex_bd.Thm_GlobalTheory_HCChar_continuous_weylDisc
import Theorems.hex_88.hex_be.Thm_GlobalTheory_HCChar_continuous_ujMat
import Theorems.hex_a4.hex_d3.Thm_GlobalTheory_HCChar_det_ujMat_ne_zero
import Theorems.hex_b4.hex_c3.Thm_GlobalTheory_HCChar_IsCartanSub_isClosed
import Theorems.hex_7a.hex_de.Thm_GlobalTheory_HCChar_IsCartanSub_le_cent
import Theorems.hex_5d.hex_7d.Thm_GlobalTheory_HCChar_IsCartanSub_isMulRightInvariant
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HCChar
namespace GlobalTheory.Published
namespace WeylIntegrationFormula
theorem _root_.solution (h : WeylIntegrationFormula) {n : ℕ} {ε : Fin n → Bool}
    (μ : Measure (UJ ε)) [μ.IsHaarMeasure] {𝒯 : Finset (Subgroup (UJ ε))} (h𝒯 : IsCartanSystem 𝒯)
    (dt : ∀ T : Subgroup (UJ ε), Measure T) (hdt : ∀ T ∈ 𝒯, (dt T).IsHaarMeasure) {f Θ : UJ ε → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hΘ : LocallyIntegrable Θ μ)
    (hcl : ∀ s x, IsRegSS (ujMat ε s) → Θ (x⁻¹ * s * x) = Θ s) :
    (∀ T ∈ 𝒯, Integrable (fun t : T => ‖weylDisc (ujMat ε t)‖ * Θ t * quotInt T (dt T) μ (conjFn t f)) (dt T)) ∧
      ∫ g, f g * Θ g ∂μ = ∑ T ∈ 𝒯, (weylOrder T : ℂ)⁻¹ *
        ∫ t : T, ‖weylDisc (ujMat ε t)‖ * Θ t * quotInt T (dt T) μ (conjFn t f) ∂dt T := by
  obtain ⟨-, hw, hW⟩ := h n ε
  have hb : ∀ T : Subgroup (UJ ε), ∃ b : UJ ε → ℝ≥0∞, Measurable b ∧
      (T ∈ 𝒯 → quotMeas T (dt T) μ = (μ.withDensity b).map (mk T)) := fun T => by
    by_cases hT : T ∈ 𝒯
    · have := hdt T hT
      have := (h𝒯.1 T hT).isMulRightInvariant (dt T)
      obtain ⟨b, hb, h1⟩ := exists_bruhat (h𝒯.1 T hT).isClosed (dt T)
      exact ⟨b, hb, fun _ => (isQuotMeasure_quotMeas (dt T) μ (h𝒯.1 T hT).isClosed).eq_map hb h1⟩
    · exact ⟨0, measurable_zero, fun h => absurd h hT⟩
  choose b hb hν using hb
  let d : ∀ T : Subgroup (UJ ε), T → ℝ≥0 := fun T t => (weylOrder T : ℝ≥0)⁻¹ * ‖weylDisc (ujMat ε t)‖₊
  have hd : ∀ T, Measurable (d T) := fun T => (continuous_const.mul (continuous_weylDisc
    (continuous_ujMat.comp continuous_subtype_val) fun t => det_ujMat_ne_zero _).nnnorm).measurable
  let Φ : ∀ T : Subgroup (UJ ε), T × UJ ε → UJ ε := fun T p => p.2⁻¹ * p.1 * p.2
  have hΦ : ∀ T, Measurable (Φ T) := fun T =>
    (measurable_snd.inv.mul (measurable_subtype_coe.comp measurable_fst)).mul measurable_snd
  let m : ∀ T : Subgroup (UJ ε), Measure (T × UJ ε) := fun T =>
    ((dt T).withDensity fun t => d T t).prod (μ.withDensity (b T))
  have hμ : μ = ∑ T ∈ 𝒯, (m T).map (Φ T) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [hW μ 𝒯 h𝒯 dt hdt F hF, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hm : Measurable fun p => F (Φ T p) := hF.comp (hΦ T)
    rw [lintegral_map hF (hΦ T), lintegral_prod _ hm.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ (hd T).coe_nnreal_ennreal hm.lintegral_prod_right',
      ← lintegral_const_mul' _ _ (by simpa using hw T (h𝒯.1 T hT))]
    refine lintegral_congr fun t => ?_
    have hi : LeftInv T fun x => F (x⁻¹ * t * x) := fun u hu x => by
      have : (u * x)⁻¹ * t * (u * x) = x⁻¹ * (u⁻¹ * (t * u)) * x := by group
      simp only [this, ← mem_cent.1 ((h𝒯.1 T hT).le_cent t.2 hu), inv_mul_cancel_left]
    have h2 := lintegral_map (μ := μ.withDensity (b T)) (measurable_descend hi
      (hF.comp ((measurable_inv.mul_const _).mul measurable_id))) (measurable_mk (Γ := T))
    simp only [hi.descend_mk] at h2
    rw [hν T hT, ← mul_assoc]
    refine congrArg₂ _ ?_ h2
    simp [d, ENNReal.coe_inv, hw T (h𝒯.1 T hT), enorm]
  have hI : Integrable (fun g => f g * Θ g) (∑ T ∈ 𝒯, (m T).map (Φ T)) :=
    hμ ▸ hΘ.integrable_smul_left_of_hasCompactSupport hf hc
  rw [integrable_finsetSum_measure] at hI
  have key : ∀ T ∈ 𝒯, ∀ t : T, d T t • ∫ x, f (Φ T (t, x)) * Θ (Φ T (t, x)) ∂μ.withDensity (b T) =
      (weylOrder T : ℂ)⁻¹ * (‖weylDisc (ujMat ε t)‖ * Θ t * quotInt T (dt T) μ (conjFn t f)) := fun T hT t => by
    by_cases h0 : weylDisc (ujMat ε t) = 0
    · simp [d, h0]
    have hr := (weylDisc_ne_zero_iff (det_ujMat_ne_zero _)).1 h0
    have hi := leftInv_conjFn ((h𝒯.1 T hT).le_cent t.2) f
    have h2 := integral_map (μ := μ.withDensity (b T)) (measurable_mk (Γ := T)).aemeasurable (measurable_descend hi
      (hf.measurable.comp ((measurable_inv.mul_const _).mul measurable_id))).aestronglyMeasurable
    simp only [hi.descend_mk] at h2
    simp only [Φ, hcl _ _ hr, integral_mul_const]
    rw [quotInt, hν T hT, h2]
    simp only [d, conjFn, NNReal.smul_def, Complex.real_smul]
    push_cast
    ring
  have hI' : ∀ T ∈ 𝒯, Integrable (fun p => f (Φ T p) * Θ (Φ T p)) (m T) := fun T hT =>
    (integrable_map_measure (hI T hT).1 (hΦ T).aemeasurable).1 (hI T hT)
  refine ⟨fun T hT => ?_, ?_⟩
  · have h1 := (integrable_withDensity_iff_integrable_smul (hd T)).1 (hI' T hT).integral_prod_left
    simp only [key T hT] at h1
    exact (integrable_const_mul_iff (IsUnit.mk0 _ (inv_ne_zero (by exact_mod_cast hw T (h𝒯.1 T hT)))) _).1 h1
  · conv_lhs => rw [hμ]
    rw [integral_finsetSum_measure hI]
    refine Finset.sum_congr rfl fun T hT => ?_
    have := hdt T hT
    have : LocallyCompactSpace T := (h𝒯.1 T hT).isClosed.locallyCompactSpace
    rw [integral_map (hΦ T).aemeasurable (hI T hT).1, integral_prod _ (hI' T hT),
      integral_withDensity_eq_integral_smul (hd T), ← integral_const_mul]
    exact integral_congr_ae (.of_forall (key T hT))
end WeylIntegrationFormula
end GlobalTheory.Published
