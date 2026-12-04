-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.quotient_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:23:35.719262+00:00
-- url     : https://prove2.me/submissions/1fee2994-1954-4f30-90e0-3c1c02c96a3c

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Theorems.hex_3d.hex_22.Thm_Formalism_MainNotions_BigCellDensity_det_unit_of_UH
import Theorems.hex_75.hex_20.Thm_Formalism_MainNotions_BigCellDensity_cont_act
import Theorems.hex_e5.hex_78.Thm_Formalism_MainNotions_BigCellDensity_meas_act
import Theorems.hex_8c.hex_ca.Thm_P2M_Formalism_MainNotions_BigCellDensity_meas_act__89bec981fc13
import Theorems.hex_62.hex_24.Thm_Formalism_MainNotions_BigCellDensity_pair_inPair
import Theorems.hex_43.hex_f9.Thm_Formalism_MainNotions_BigCellDensity_mp_stab
import Theorems.hex_48.hex_89.Thm_Formalism_MainNotions_BigCellDensity_rootHaar_gen
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_d5.hex_6d.Thm_Formalism_FourierDecayAlt_P_B2x9_ae_mem
import Theorems.hex_b0.hex_fb.Thm_Formalism_FourierDecayAlt_P_B7_ae_mem
import Theorems.hex_b3.hex_0f.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_act_act
import Theorems.hex_7e.hex_7d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_mem
import Theorems.hex_46.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_closedR
import Theorems.hex_e3.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_N
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_1f.hex_09.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_meas
import Theorems.hex_e7.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_nonneg
import Theorems.hex_44.hex_c1.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_norm
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_f0.hex_4f.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_ae_mem
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9d.hex_d4.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_ae_mem
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ce.hex_c4.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_ae_mem
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_46.hex_ff.Thm_QnRdSkewW_ae_mem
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.QnWCellW.cN_val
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.BigCellDensity
theorem _root_.solution : QuotExists := by
  intro k0 r L γ g μR hc hκ0 hκ1 hrep hrel hroot
  obtain ⟨hH, hI⟩ := rootHaar_gen L γ g μR hc hrep hroot
  have : SigmaFinite μR := Formalism.FourierDecayAlt.P.Dx2.OrbJ.sigmaF hH
  have : SigmaFinite L.μW := L.hμW.1.1
  have : SigmaFinite L.μW' := L.hμW'.1.1
  have : SigmaFinite L.μN := (Formalism.MainNotions.BridgeCSB.haarLieN (k0 + 1) r L.κN hκ0 hκ1).1
  have hgu : IsUnit g.det := det_unit_of_UH hrep.1
  have : SFinite (pairMeas L) := by unfold pairMeas; infer_instance
  set M : ℝ := 2 * ((r : ℝ) + 1) ^ 2 + 1 with hMdef
  have hM : 2 * ((r : ℝ) + 1) ^ 2 < M := by rw [hMdef]; linarith
  have hM0 : (0 : ℝ) ≤ M := by rw [hMdef]; positivity
  set θ := Formalism.FourierDecayAlt.P.Dx3.cut μR M with hθdef
  have hθm : Measurable θ := Formalism.FourierDecayAlt.P.Dx3.cut_meas M
  have hθ0 : ∀ p, 0 ≤ θ p := Formalism.FourierDecayAlt.P.Dx3.cut_nonneg μR M
  have hθ1 : ∀ p : PairSp (k0 + 1) r, InPair L p → ∫ x, θ (stabAct g (Matrix.of x) p) ∂μR = 1 :=
    fun p hp => Formalism.FourierDecayAlt.P.Dx3.cut_norm hH hM0 (hI M hM) p hp.2.1
  refine ⟨(pairMeas L).withDensity (fun p => ENNReal.ofReal (θ p)), ?_⟩
  intro f hf
  have hdens : Measurable fun p => ENNReal.ofReal (θ p) := ENNReal.measurable_ofReal.comp hθm
  have hinner : Measurable fun x => ∫⁻ a, f (stabAct g (Matrix.of a) x) ∂μR :=
    Measurable.lintegral_prod_right' (hf.comp (meas_act g))
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hinner]
  simp only [Pi.mul_apply]
  have e1 : ∀ x, ENNReal.ofReal (θ x) * ∫⁻ a, f (stabAct g (Matrix.of a) x) ∂μR =
      ∫⁻ a, ENNReal.ofReal (θ x) * f (stabAct g (Matrix.of a) x) ∂μR := fun x =>
    (lintegral_const_mul _ (hf.comp (meas_act' g x))).symm
  simp_rw [e1]
  have hm2 : Measurable (Function.uncurry fun (x : PairSp (k0 + 1) r) (a : Mt (k0 + 1) r) =>
      ENNReal.ofReal (θ x) * f (stabAct g (Matrix.of a) x)) :=
    (hdens.comp measurable_fst).mul (hf.comp (meas_act g))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  have hinv : μR.map Formalism.FourierDecayAlt.B2.invM = μR :=
    Formalism.FourierDecayAlt.P.haar_measure_inversion (k0 + 1) r _ μR (Formalism.FourierDecayAlt.P.Dx2.OrbJ.closedR hgu) hH
  have haem : AEMeasurable Formalism.FourierDecayAlt.B2.invM μR := by
    by_contra h
    have h0 := Measure.map_of_not_aemeasurable h
    rw [hinv] at h0
    exact hH.ne_zero h0
  set G : Mt (k0 + 1) r → PairSp (k0 + 1) r → ENNReal :=
    fun a y => ENNReal.ofReal (θ (stabAct g (Matrix.of (Formalism.FourierDecayAlt.B2.invM a)) y)) * f y with hGdef
  have e2 : ∀ᵐ a ∂μR, ∫⁻ x, ENNReal.ofReal (θ x) * f (stabAct g (Matrix.of a) x) ∂(pairMeas L) =
      ∫⁻ y, G a y ∂(pairMeas L) := by
    filter_upwards [Formalism.FourierDecayAlt.P.Dx2.OrbJ.ae_mem hH] with a ha
    have hmp := mp_stab L hκ0 hκ1 (g := g) (a := Matrix.of a) ha
    have hau : IsUnit (Matrix.of a : Matrix _ _ ℂ).det := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_N ha.1
    have hGm : Measurable (G a) :=
      (ENNReal.measurable_ofReal.comp (hθm.comp ((meas_act g).comp (measurable_id.prodMk measurable_const)))).mul hf
    rw [← hmp.lintegral_comp hGm]
    refine lintegral_congr fun x => ?_
    have hx : stabAct g (Matrix.of (Formalism.FourierDecayAlt.B2.invM a)) (stabAct g (Matrix.of a) x) = x :=
      Formalism.FourierDecayAlt.P.Dx2.OrbJ.act_act g hgu hau x
    simp only [hGdef, hx]
  rw [lintegral_congr_ae e2]
  have hm3 : AEMeasurable (Function.uncurry G) (μR.prod (pairMeas L)) := by
    have h1 : AEMeasurable (fun q : Mt (k0 + 1) r × PairSp (k0 + 1) r => (Formalism.FourierDecayAlt.B2.invM q.1, q.2))
        (μR.prod (pairMeas L)) :=
      (haem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
    have h2 : Measurable (fun q : Mt (k0 + 1) r × PairSp (k0 + 1) r =>
        ENNReal.ofReal (θ (stabAct g (Matrix.of q.1) q.2)) * f q.2) :=
      (ENNReal.measurable_ofReal.comp (hθm.comp (cont_act g).measurable)).mul (hf.comp measurable_snd)
    have e : Function.uncurry G = (fun q : Mt (k0 + 1) r × PairSp (k0 + 1) r =>
        ENNReal.ofReal (θ (stabAct g (Matrix.of q.1) q.2)) * f q.2) ∘ (fun q => (Formalism.FourierDecayAlt.B2.invM q.1, q.2)) := by
      funext q
      simp only [Function.uncurry, Function.comp_apply, hGdef]
    rw [e]
    exact h2.comp_aemeasurable h1
  rw [lintegral_lintegral_swap hm3]
  refine lintegral_congr_ae ?_
  filter_upwards [pair_inPair L hκ0 hκ1] with y hy
  simp only [hGdef]
  have ham : AEMeasurable (fun b : Mt (k0 + 1) r => ENNReal.ofReal (θ (stabAct g (Matrix.of b) y))) μR :=
    (ENNReal.measurable_ofReal.comp (hθm.comp (meas_act' g y))).aemeasurable
  rw [lintegral_mul_const'' _ (by
    have := (ENNReal.measurable_ofReal.comp (hθm.comp (meas_act' g y))).comp_aemeasurable haem
    exact this)]
  have e3 : ∫⁻ a, ENNReal.ofReal (θ (stabAct g (Matrix.of (Formalism.FourierDecayAlt.B2.invM a)) y)) ∂μR =
      ∫⁻ b, ENNReal.ofReal (θ (stabAct g (Matrix.of b) y)) ∂μR := by
    calc ∫⁻ a, ENNReal.ofReal (θ (stabAct g (Matrix.of (Formalism.FourierDecayAlt.B2.invM a)) y)) ∂μR
        = ∫⁻ b, ENNReal.ofReal (θ (stabAct g (Matrix.of b) y)) ∂(μR.map Formalism.FourierDecayAlt.B2.invM) :=
          (lintegral_map' (by rw [hinv]; exact ham) haem).symm
      _ = _ := by rw [hinv]
  have hint : Integrable (fun b : Mt (k0 + 1) r => θ (stabAct g (Matrix.of b) y)) μR := by
    by_contra h
    have h1 := hθ1 y hy
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  rw [e3, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun b => hθ0 _), hθ1 y hy,
    ENNReal.ofReal_one, one_mul]
end Formalism.MainNotions.BigCellDensity
