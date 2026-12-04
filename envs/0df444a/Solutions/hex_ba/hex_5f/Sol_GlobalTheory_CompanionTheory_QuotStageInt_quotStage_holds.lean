-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotStageInt.quotStage_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:08:34.279966+00:00
-- url     : https://prove2.me/submissions/b7230cd7-36ec-493f-88e3-e5add89adf69

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_b7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
import Theorems.hex_03.hex_6c.Thm_GlobalTheory_CompanionTheory_QuotStageInt_exists_normaliser
import Theorems.hex_00.hex_1d.Thm_GlobalTheory_CompanionTheory_QuotStageInt_count_inv
import Theorems.hex_78.hex_8d.Thm_GlobalTheory_CompanionTheory_QuotStageInt_quotIntegral_strict
import Theorems.hex_60.hex_36.Thm_GlobalTheory_CompanionTheory_QuotStageInt_map_discrete
import Theorems.hex_d4.hex_70.Thm_GlobalTheory_CompanionTheory_QuotStageInt_stage_normaliser
import Theorems.hex_82.hex_53.Thm_GlobalTheory_CompanionTheory_QuotStageInt_integral_stage
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e9.hex_db.Thm_GlobalTheory_CompanionTheory_QuotNorm_ae_lt_top_of_normaliser
import Theorems.hex_0a.hex_30.Thm_GlobalTheory_CompanionTheory_QuotNorm_quotIntegral_eq
import Theorems.hex_cf.hex_a2.Thm_GlobalTheory_CompanionTheory_QuotUnfold_exists_strict_domain
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_71.hex_d9.Thm_PositivityTheory_Rg_Tf_Loc_lintegral_normaliser_eq
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotStageInt
namespace GlobalTheory.CompanionTheory.QuotStageInt
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.QuotStage := by
  intro G _ _ _ _ _ _ _ μ _ T μT _ _ Γ₀ F hT hdisc hF hFΓ hfin
  classical
  haveI := hdisc
  haveI : LocallyCompactSpace T := hT.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology T := IsEmbedding.subtypeVal.secondCountableTopology
  haveI : SigmaCompactSpace T := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaFinite μT := Measure.IsHaarMeasure.sigmaFinite μT
  haveI : SigmaCompactSpace G := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  haveI : μT.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self μT]; infer_instance
  haveI : SecondCountableTopology Γ₀ := IsEmbedding.subtypeVal.secondCountableTopology
  haveI : Countable Γ₀ := countable_of_Lindelof_of_discrete
  haveI : DiscreteTopology (Γ₀.map T.subtype) := map_discrete T Γ₀
  haveI : Countable (Γ₀.map T.subtype) :=
    (Γ₀.equivMapOfInjective T.subtype T.subtype_injective).toEquiv.surjective.countable
  haveI : (Measure.count : Measure (Γ₀.map T.subtype)).IsInvInvariant := count_inv
  obtain ⟨σ, hσ⟩ := exists_normaliser T hT μT
  obtain ⟨D, hDm, hD⟩ := GlobalTheory.CompanionTheory.QuotUnfold.exists_strict_domain Γ₀
  have hρ := stage_normaliser Γ₀ hDm hD hσ
  have hFH : ∀ h ∈ Γ₀.map T.subtype, ∀ x, F (h * x) = F x := by
    intro h hh x
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hh
    exact hFΓ γ hγ x
  have hmt : ∀ x, Measurable fun t : T => F ((t : G) * x) := fun x =>
    hF.comp (measurable_subtype_coe.mul_const x)
  have hΓt : ∀ x, ∀ h ∈ Γ₀, ∀ t : T, F (((h * t : T) : G) * x) = F ((t : G) * x) := by
    intro x h hh t
    have := hFΓ h hh ((t : G) * x)
    simpa [mul_assoc] using this
  have hin : ∀ x, quotIntegral μT Γ₀ Measure.count (fun t : T => F ((t : G) * x)) =
      ∫ t in D, F ((t : G) * x) ∂μT := fun x =>
    quotIntegral_strict hDm hD (hmt x) (hΓt x)
  have hΦm : Measurable fun x => ∫ t in D, F ((t : G) * x) ∂μT := by
    have hj : Measurable fun p : G × T => F ((p.2 : G) * p.1) :=
      hF.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := μT.restrict D)).measurable
  have hΦT : ∀ s ∈ T, ∀ x, ∫ t in D, F ((t : G) * (s * x)) ∂μT = ∫ t in D, F ((t : G) * x) ∂μT := by
    intro s hs x
    let s' : T := ⟨s, hs⟩
    let D' : Set T := (fun t => t * s'⁻¹) ⁻¹' D
    have hD'm : MeasurableSet D' := (measurable_mul_const _) hDm
    have hD' : ∀ t : T, ∃! h : Γ₀, (h : T) * t ∈ D' := by
      intro t
      obtain ⟨h, h₁, hu⟩ := hD (t * s'⁻¹)
      exact ⟨h, by simpa [D', mul_assoc] using h₁, fun k hk => hu k (by simpa [D', mul_assoc] using hk)⟩
    have e : ∫ t in D, F ((t : G) * (s * x)) ∂μT = ∫ t in D', F ((t : G) * x) ∂μT := by
      rw [← integral_indicator hDm, ← integral_indicator hD'm]
      refine (integral_mul_right_eq_self _ s'⁻¹).symm.trans ?_
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      beta_reduce
      by_cases ht : t * s'⁻¹ ∈ D
      · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ D' from ht)]
        simp [s', mul_assoc]
      · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ D' from ht)]
    rw [e, ← quotIntegral_strict hD'm hD' (hmt x) (hΓt x), hin]
  have hΨ : (fun x => quotIntegral μT Γ₀ Measure.count fun t : T => F ((t : G) * x)) =
      fun x => ∫ t in D, F ((t : G) * x) ∂μT := funext hin
  rw [hΨ, GlobalTheory.CompanionTheory.QuotNorm.quotIntegral_eq hF hFH hρ,
    GlobalTheory.CompanionTheory.QuotNorm.quotIntegral_eq hΦm hΦT hσ]
  have hfin' : ∫⁻ x, ‖F x‖ₑ * ∫⁻ t in D, σ (((t⁻¹ : T) : G) * x) ∂μT ∂μ ≠ ∞ := by
    have hex : ∃ ρ, IsQuotNormaliser (Γ₀.map T.subtype) Measure.count ρ := ⟨_, hρ⟩
    rw [quotLIntegral, dif_pos hex] at hfin
    rwa [lintegral_normaliser_eq hF.enorm (fun h hh g => by simp only [hFH h hh g]) hρ hex.choose_spec]
  exact integral_stage μ (μT.restrict D) hF hσ.1
    (GlobalTheory.CompanionTheory.QuotNorm.ae_lt_top_of_normaliser hρ) hfin'
end GlobalTheory.CompanionTheory.QuotStageInt
