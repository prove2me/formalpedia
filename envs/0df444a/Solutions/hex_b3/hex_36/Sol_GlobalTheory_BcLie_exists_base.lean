-- Prove2me | solution 1 for GlobalTheory.BcLie.exists_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:46:14.405568+00:00
-- url     : https://prove2.me/submissions/163bd810-3db3-420d-be2e-c2bb2f08d58d

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_44.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVarietyAltAlt
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimEqDimGrAdd
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Definitions.hex_6d.hex_27.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsTrueModelOver
import Definitions.hex_46.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsVectorBundleGluing
import Definitions.hex_7a.hex_95.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChart
import Definitions.hex_93.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChartNorm
import Definitions.hex_d0.hex_8f.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericValuation
import Definitions.hex_2f.hex_da.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericIntegral
import Definitions.hex_bc.hex_f1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGradedSectionFlag
import Definitions.hex_1e.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisor
import Definitions.hex_2a.hex_62.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorMetric
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorAlt
import Definitions.hex_c4.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactVectorBundle
import Definitions.hex_cb.hex_1f.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagConnectionAdapted
import Definitions.hex_c7.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IsPullbackOfUniquePoints
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactTriangularOver
import Definitions.hex_40.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagPolynomialDimension
import Definitions.hex_a4.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFrameTrueModel
import Definitions.hex_87.hex_6f.Def_Development_AutomorphicArithmetic_DivisorFrames_SmoothFrameGeneric
import Definitions.hex_20.hex_04.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingBijectiveMultiplicity
import Definitions.hex_d5.hex_13.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrame
import Definitions.hex_43.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrameAlt
import Definitions.hex_ae.hex_8e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_NonemptyBunModel
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_01.hex_a8.Thm_Formalism_GM_Top_lieMat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_aa.hex_7e.Thm_GlobalTheory_BcLie_isLie_of_exists
import Theorems.hex_c4.hex_9e.Thm_GlobalTheory_BcLie_isUnit_det_lieMat
import Theorems.hex_52.hex_23.Thm_GlobalTheory_BcLie_le_inf_pre
import Theorems.hex_50.hex_fd.Thm_GlobalTheory_BcLie_lieMat_lieMat
import Theorems.hex_b6.hex_86.Thm_GlobalTheory_BcLie_lieMat_map
import Theorems.hex_3c.hex_ac.Thm_GlobalTheory_BcLie_lieMat_mul
import Theorems.hex_82.hex_7b.Thm_GlobalTheory_CoverDeg_j_genericPoint
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_74.hex_66.Thm_GlobalTheory_FormalLog_pt_apply
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_bb.hex_cc.Thm_GlobalTheory_ModelBirational_j_genericPoint
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_c3.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pt_apply
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_66.hex_ca.Thm_UpperTheory_exists_true_model_over
import Theorems.hex_85.hex_ca.Thm_UpperTheory_exists_vector_bundle_gluing
import Theorems.hex_24.hex_a8.Thm_UpperTheory_frame_generic_chart
import Theorems.hex_5e.hex_e5.Thm_UpperTheory_frame_generic_chart_norm
import Theorems.hex_0f.hex_a0.Thm_UpperTheory_frame_generic_integral
import Theorems.hex_fa.hex_30.Thm_UpperTheory_frame_generic_valuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
namespace GlobalTheory.BcLie
theorem _root_.solution {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)} {Y : Var F} {ρ : Y.X ⟶ gen Z}
    (hρ : ρ ≫ genStr Z ≫ spMap e.toRingHom = Y.str) (g : GenFrame e ρ) :
    ∃ N : GlobalTheory.TrueGeo.Model Y, ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme N.X ∧ ∀ (τ : E →+* ℂ) (dual : Bool),
      ∃ (M : N.X.Modules) (_ : IsVB M (Dw.mult τ)) (A : Chart M (Dw.mult τ) → Matrix _ _ Y.Fn),
        IsLie g τ N.j dual A ∧ IsLat g τ N.j dual A := by
  obtain ⟨N, ρ', hN, hρ', hS⟩ := UpperTheory.exists_true_model_over E H Dw l Xo c Z F e Y ρ hρ g
  refine ⟨N, hN, fun τ dual => ?_⟩
  have := N.ar.isIntegral
  choose V P hz hVP using hS τ
  have hj : N.j (genericPoint Y.X) = genericPoint N.X := GlobalTheory.ModelBirational.j_genericPoint N
  have hV : ∀ z, ⊤ ≤ (genericPt Y ≫ N.j) ⁻¹ᵁ V z := fun z => (hVP z).choose_spec.choose
  have hP : ∀ z, IsUnit (P z).det := fun z => by
    obtain ⟨_, _, _, _, _, _, -, -, h, -⟩ := hVP z
    exact h
  obtain ⟨M, hM, A, hA, hch⟩ := UpperTheory.exists_vector_bundle_gluing N.X Y.Fn (genericPt Y ≫ N.j)
    (fun p => by
      rw [Scheme.Hom.comp_apply, ← hj]
      exact congrArg N.j ((GlobalTheory.FlagBundle.ratOf Y).pt_apply p))
    _ N.X V hV (fun z => lieMat dual (P z)) (fun z => ⟨z, hz z⟩) (fun z => isUnit_det_lieMat dual (hP z)) fun z z' => by
      obtain ⟨T, hT, h⟩ := UpperTheory.frame_generic_chart E H Dw l Xo c _ _ Z F e Y ρ hρ g τ N.X N.j ρ' hj hρ' _ _ _ _ (hVP z) (hVP z')
        (le_inf_pre (hV z) (hV z'))
      exact ⟨lieMat dual T, by rw [h, lieMat_mul, lieMat_map _ _ hT]⟩
  choose ch hU hch using hch
  have hL : IsLie g τ N.j dual A := isLie_of_exists hA fun y => ⟨ch (N.j y), hU _ ▸ hz _, by
    rw [hch, lieMat_lieMat _ (hP _)]
    exact UpperTheory.frame_generic_chart_norm E H Dw l Xo c _ _ Z F e Y ρ hρ g τ N.X N.j ρ' hρ' _ _ (hVP _) y (hz _)⟩
  refine ⟨M, hM, A, hL, UpperTheory.frame_generic_valuation E H Dw l Xo c _ _ Z F e Y ρ hρ g τ N.X N.j M hM dual A hL fun z =>
    ⟨ch z, hU _ ▸ hz _, ?_⟩⟩
  rw [hch, lieMat_lieMat _ (hP _), hU]
  exact UpperTheory.frame_generic_integral E H Dw l Xo c _ _ Z F e Y ρ hρ g τ N.X N.j ρ' hρ' _ _ (hVP _)
end GlobalTheory.BcLie
