-- Prove2me | solution 1 for GlobalTheory.ChernDegree.first_chern_integral_eq_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:00.383498+00:00
-- url     : https://prove2.me/submissions/4676d720-1bb9-4efb-aefc-9225db801d19

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_c2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapEqOfMemPtsIn
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExceptional
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurveStatement
import Definitions.hex_77.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveSingularPointsFiniteStatement
import Definitions.hex_4f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPointsStatement
import Definitions.hex_f2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SaturatedCokernelVectorBundleStatement
import Definitions.hex_4a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationArithmeticCurveStatement
import Definitions.hex_30.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCurveSmoothNearPointStatement
import Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreePullbackFiniteStatement
import Definitions.hex_82.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartSmoothStatement
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralEqOrderSumStatement
import Definitions.hex_85.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreeEqOrderSumStatement
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointSumOverResiduesStatement
import Definitions.hex_fd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIntegralEqDegree
import Theorems.hex_32.hex_d1.Thm_GlobalTheory_ChernDegree_cxDeg_eq_ratDeg
import Theorems.hex_ee.hex_17.Thm_GlobalTheory_ChernDegree_chernIntegrableOn_one
import Theorems.hex_10.hex_fa.Thm_GlobalTheory_ChernDegree_finsum_chernInt
import Theorems.hex_18.hex_65.Thm_GlobalTheory_ChernDegree_chartSmooth_of_isCInf
import Theorems.hex_06.hex_38.Thm_GlobalTheory_ChernDegree_ChartSmooth_chernInt_pull
import Theorems.hex_7b.hex_e1.Thm_GlobalTheory_ChernDegree_isCInf_detWeight_pull
import Theorems.hex_cd.hex_7e.Thm_GlobalTheory_ChernDegree_chartSmooth_detWeight
import Theorems.hex_9b.hex_52.Thm_GlobalTheory_AlgChart_exists_of_etale
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_8b.hex_bb.Thm_GlobalTheory_IsArithVar_finite_emb
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_76.hex_61.Thm_GlobalTheory_ModelCharts_exists_etale_coords_of_opens
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_25.hex_1e.Thm_GlobalTheory_T_normal_curve_smooth_near_point
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_T_normalisation_arithmetic_curve
import Theorems.hex_22.hex_ff.Thm_GlobalTheory_T_rational_degree_pullback_finite
import Theorems.hex_b3.hex_7d.Thm_GlobalTheory_T_rational_fibre_projective_curve
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_b2.hex_8c.Thm_GlobalTheory_VMetric_IsCInfNorm_pull_isCInf_of_local
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GlobalTheory GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.CechPic (cls)
open GlobalTheory.LB (toMod)
open Limits (cokernel IsZero)
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ChernDegree
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
variable {E : X.Modules} {r : ℕ} {h : VMetric p E r}
namespace GlobalTheory.ChernDegree
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k), IsArithVar p 1 → ∀ (E : X.Modules) (r : ℕ) (h : VMetric p E r), h.IsCInfNorm → h.FirstChernIntegrable ∧ h.first_chern_integral = cxDeg p E r := by
  intro k _ X p hX E r h H
  have := hX.isIntegral
  have := hX.finite_emb
  obtain ⟨Y, _, ν, _, hn, hY, hg, hd⟩ := GlobalTheory.T.normalisation_arithmetic_curve k X p hX
  have hl := GlobalTheory.T.normal_curve_smooth_near_point k Y _ hY hn
  have hs : GenSmooth (ν ≫ p) 1 := fun σ => ⟨⟨AlgChart _ σ 1, id, fun y => by
    obtain ⟨W, hW, _⟩ := hl σ y
    obtain ⟨U, x, hU, hz, hx⟩ := ModelCharts.exists_etale_coords_of_opens (ν ≫ p) 1 W
      (mem_ptsIn.1 hW)
    obtain ⟨c, hc, -⟩ := AlgChart.exists_of_etale hU x hx (mem_ptsIn.2 hz)
    exact ⟨c, hc⟩⟩⟩
  have hc (σ) : ((h.met σ).detWeight.pull ν rfl).IsCInf :=
    isCInf_detWeight_pull (H.pull_isCInf_of_local ν hl)
  have key (σ) := (chartSmooth_detWeight (σ := σ) H).chernInt_pull hX hY rfl hg hd
    (chartSmooth_of_isCInf (hc σ)) ((hs σ).elim fun R => chernIntegrableOn_one hY.isProjOver R (hc σ))
  refine ⟨fun σ => (key σ).1, mul_left_cancel₀ (Nat.cast_ne_zero.2 hd) ?_⟩
  have e := finsum_chernInt hY hs (Semi.LB.isLB_pull h.isVB.isLB_det ν) hc
  rw [finsum_congr fun σ => (key σ).2, ← mul_finsum, GlobalTheory.T.rational_degree_pullback_finite k X p Y ν
    (GlobalTheory.T.rational_fibre_projective_curve k X p hX) (GlobalTheory.T.rational_fibre_projective_curve k Y _ hY) hg _ h.isVB.isLB_det] at e
  rw [cxDeg_eq_ratDeg hX h.isVB]
  exact e.trans (by push_cast; rfl)
end GlobalTheory.ChernDegree
