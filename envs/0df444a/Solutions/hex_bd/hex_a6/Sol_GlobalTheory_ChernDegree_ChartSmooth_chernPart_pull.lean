-- Prove2me | solution 1 for GlobalTheory.ChernDegree.ChartSmooth.chernPart_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:20:47.732174+00:00
-- url     : https://prove2.me/submissions/adbac650-128d-4f1e-867f-03edd1385e3b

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
import Theorems.hex_e3.hex_e0.Thm_GlobalTheory_ChernDegree_ChartSmooth_chernDens_trans
import Theorems.hex_37.hex_fb.Thm_GlobalTheory_ChernDegree_ChartSmooth_chernDens_pull
import Theorems.hex_71.hex_c4.Thm_GlobalTheory_AlgChart_chernDens_trans
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_AlgChart_holo_trans
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_b0.hex_08.Thm_GlobalTheory_CxPts_t2Space_cxPts_of_isProjOver
import Theorems.hex_e0.hex_65.Thm_GlobalTheory_FlagPull_exists_finite_exceptional
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_glueMeas_univ_eq_mul_of_fibre_encard_eq
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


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
variable {B : LB X} {D : ℕ} {φ : Weight p σ B} {y : CxPts p σ}
namespace GlobalTheory.ChernDegree
namespace ChartSmooth
theorem _root_.solution [IsIntegral X] [IsIntegral Y] (h : ChartSmooth 1 φ)
    {q : Y ⟶ Sp k} (hp : IsArithVar p 1) (hq : IsArithVar q 1) {π : Y ⟶ X} (hπ : π ≫ p = q)
    (hg : π (genericPoint Y) = genericPoint X) (hd : π.residueDegree (genericPoint Y) ≠ 0)
    (h' : ChartSmooth 1 (φ.pull π hπ)) (ε : ℤˣ) : (φ.pull π hπ).chernPart 1 ε univ =
      π.residueDegree (genericPoint Y) * φ.chernPart 1 ε univ := by
  obtain ⟨T, hT, hT', hf, hc⟩ :=
    FlagPull.exists_finite_exceptional k X p Y q hp hq π hπ hg hd σ
  have := CxPts.t2Space_cxPts_of_isProjOver σ hp.isProjOver
  have := CxPts.t2Space_cxPts_of_isProjOver σ hq.isProjOver
  have := CxPts.secondCountableTopology_of_isProjOver (σ := σ) hp.isProjOver
  have := CxPts.secondCountableTopology_of_isProjOver (σ := σ) hq.isProjOver
  refine GlobalTheory.T.glueMeas_univ_eq_mul_of_fibre_encard_eq 1 one_ne_zero (CxPts p σ) (CxPts q σ) (AlgChart p σ 1) (AlgChart q σ 1) _ _ _ _
    (fun c c' => c.holo_trans c') (fun c c' y hy hy' => ?_)
    (fun c c' => c.holo_trans c') (fun c c' y hy hy' => ?_)
    _ (PtsOver.continuous_map π hπ _) T hT hT' _ hd hf fun z hz => ?_
  · rw [h.chernDens_trans c c' hy hy', mul_left_comm, ENNReal.ofReal_mul (sq_nonneg _)]
  · rw [h'.chernDens_trans c c' hy hy', mul_left_comm, ENNReal.ofReal_mul (sq_nonneg _)]
  · obtain ⟨c, c', h₁, h₂, h₃⟩ := hc z hz
    exact ⟨c, c', h₁, h₂, fun w hw hw' => ⟨h₃ w hw hw', by rw [h.chernDens_pull hπ c c' hw hw' h₃]⟩⟩
end ChartSmooth
end GlobalTheory.ChernDegree
