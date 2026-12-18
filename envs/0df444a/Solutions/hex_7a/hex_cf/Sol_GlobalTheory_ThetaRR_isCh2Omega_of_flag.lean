-- Prove2me | solution 1 for GlobalTheory.ThetaRR.isCh2Omega_of_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:24:40.451784+00:00
-- url     : https://prove2.me/submissions/aa1565bd-a436-499a-8f73-c28b9b1884fe

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverPullbackThetaDegree
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_fd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIntegralEqDegree
import Definitions.hex_c5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceContDiff
import Definitions.hex_48.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVector
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInv
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFinsetSumOfPeriodic
import Definitions.hex_04.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAcyclic
import Definitions.hex_c7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLineBundleStatement
import Definitions.hex_0e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeArithVarietyStatement
import Definitions.hex_60.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingMapGenericDegreeStatement
import Definitions.hex_ef.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPullbackDoublingFourthPowerStatement
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianMetricLineBundleStatement
import Definitions.hex_ee.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateWeightDoublingStatement
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRiemannFramedChartsStatement
import Definitions.hex_99.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFramedThetaStatement
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateWeightPeriodChartStatement
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnPeriodChartCoverStatement
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPushforwardLineBundleStatement
import Definitions.hex_e3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPushforwardMetricWeightsStatement
import Definitions.hex_43.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionHermitianFunctionStatement
import Definitions.hex_51.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneChainDescentFirstStatement
import Definitions.hex_f1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplecticStatement
import Definitions.hex_fa.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInvariantHermitianFunctionStatement
import Definitions.hex_b6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChernStatement
import Definitions.hex_41.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensitySiegelPeriodStatement
import Definitions.hex_cf.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralDegreeStatement
import Definitions.hex_15.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChernScalingDegreeStatement
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalDoublingIsometryStatement
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalQuadraticRelationsStatement
import Definitions.hex_69.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticRiemannRochAbelianPrintedStatement
import Definitions.hex_d0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaChernClassBound
import Theorems.hex_cd.hex_9b.Thm_GlobalTheory_ThetaRR_flagCh2_flat
import Theorems.hex_59.hex_5a.Thm_GlobalTheory_ThetaRR_isCInf_of_norm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_bc.hex_df.Thm_GlobalTheory_ChernDegree_first_chern_integral_eq_degree
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_CompHt_LieTie_scale
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_40.hex_d1.Thm_GlobalTheory_IsometryPullback_exists_flagModel_of_eq
import Theorems.hex_51.hex_56.Thm_GlobalTheory_IsometryPullback_isIsometry_symm
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_89.hex_12.Thm_GlobalTheory_PPAS_exists_isHodge_ch2Omega
import Theorems.hex_aa.hex_0a.Thm_GlobalTheory_Published_BismutKoehlerTorsionWith_flat
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_RegCoverExists_nonempty_regCover
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_ShortSpanCompare_ValueLaw_scale
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_T_flag_chern_scaling_degree
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d3.hex_36.Thm_GlobalTheory_VMetric_IsCInf_isCInfNorm
import Theorems.hex_23.hex_ff.Thm_GlobalTheory_VMetric_firstChernIntegral_eq_degree
import Theorems.hex_82.hex_2c.Thm_GlobalTheory_VMetric_isFlagCh2_ofIso
import Theorems.hex_15.hex_d7.Thm_GlobalTheory_VMetric_isIsometry_pull_id_comp
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_65.hex_2c.Thm_GlobalTheory_Weight_StrictPos_ofIso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaRR
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k}
namespace GlobalTheory.ThetaRR
theorem _root_.solution (HP : CovTop.Hypotheses2) (HD : Published.RegularAlteration)
    (HR : Published.ArithRiemannRochAbelian) {g : ℕ} {t l : ℝ}
    (hU : ∀ s ∈ siegel g, ∀ (v : symMat g) (T : Ext (1 + 1)), IsUnivTorsion g s v T →
      T ∅ = t ∧ T Finset.univ = Complex.I * (l * sdens (tauU s) (tauU v) : ℝ))
    [IsIntegral S] (hS : IsRegSurf p) (P : PPAS S) (hg : P.g = g) (hT : P.HasTheta)
    (fl : Vert.Flag (omega P.A) P.g) :
    P.IsCh2Omega p ((2 * (48 * Real.pi * l + 6 * rOne + 3 * t) + Real.log (2 * Real.pi)) / 2 *
      (P.degOmega p : ℝ)) := by
  obtain ⟨h, hh, hn, hc, hd⟩ := PPAS.exists_isHodge_ch2Omega HP.p4 k S p
    (fun Y q _ hq => RegCoverExists.nonempty_regCover HD k Y q hq) hS.toIsArithVar P
  have H := isCInf_of_norm hS hn
  have h₁ : VMetric.IsFlagCh2 H fl (P.ch2Omega p) := by
    have I := IsometryPullback.isIsometry_symm (VMetric.isIsometry_pull_id_comp k S p _ _ h).1
    obtain ⟨M, e₁, e₂⟩ := IsometryPullback.exists_flagModel_of_eq (h := h) (𝟙 S) (Category.id_comp p) hS rfl
      ((Scheme.Hom.residueDegree_id _).trans_ne one_ne_zero) (H.pull _ _) (fl.ofIso _)
    have e₃ := (e₂ _).1 (hc.2 M)
    rw [e₁, Scheme.Hom.residueDegree_id, Nat.cast_one, one_mul] at e₃
    exact (VMetric.isFlagCh2_ofIso k S p _ _ _ _ _ _ H (H.pull _ _) fl _ I).2 e₃
  have h₂ := GlobalTheory.T.flag_chern_scaling_degree HP.p4 k S p hS _ _ h H fl _ (Real.log (2 * Real.pi)) h₁
  have h₃ := flagCh2_flat HP.p4 HR hU hS P hg hT (H.scale _) hh.flat fl h₂
  have h₄ : gdeg (VMetric.det (H.scale (Real.log (2 * Real.pi)))) 1 = P.degOmega p :=
    (ChernDegree.first_chern_integral_eq_degree k S p hS.toIsArithVar _ _ _ (H.scale _).isCInfNorm).2
  rw [h₄, ← VMetric.firstChernIntegral_eq_degree H, hd] at h₃
  refine ⟨h, hh, ?_⟩
  convert hc using 1
  linarith
end GlobalTheory.ThetaRR
