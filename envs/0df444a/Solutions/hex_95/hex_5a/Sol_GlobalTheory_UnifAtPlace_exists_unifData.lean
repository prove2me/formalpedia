-- Prove2me | solution 1 for GlobalTheory.UnifAtPlace.exists_unifData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:20:51.96995+00:00
-- url     : https://prove2.me/submissions/8da5b633-3090-4aff-9631-eaf9287e3d20

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_d5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionSectionPowerStatement
import Definitions.hex_11.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreUniformizationModelStatement
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationLinearEquivUniqueStatement
import Definitions.hex_67.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationVectorOverStatement
import Definitions.hex_10.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeHeightNormFormulaStatement
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreHermitianRigidData
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_AnyUnif_tangent_and_unimodular
import Theorems.hex_dd.hex_26.Thm_GlobalTheory_CM_EllComp_exists_isPolFibre_lift
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_CM_EllComp_isVecOver_cancel
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_KeyPow_exists_isAddFundamentalDomain
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_d7.hex_5b.Thm_GlobalTheory_T_base_change_height_norm_formula
import Theorems.hex_3f.hex_90.Thm_GlobalTheory_T_polarized_fibre_uniformization_model
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_T_tangent_combination_vector_over
import Theorems.hex_9e.hex_13.Thm_GlobalTheory_T_theta_function_section_power
import Theorems.hex_a7.hex_b0.Thm_GlobalTheory_T_uniformization_linear_equiv_unique
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d1.hex_ad.Thm_GlobalTheory_exists_secMaps
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_4b.hex_75.Thm_GlobalTheory_lbIso_lbPow
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.UnifAtPlace
namespace GlobalTheory.UnifAtPlace
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K)) (ρ : (K →+* ℂ) → ℝ) (K'' : Type) [Field K''] [NumberField K''] [Algebra K K''] (h'' : HermFam K'' (Fin F.P₀.g → K'')) (P : Out.PolAV (Sp K'')) (ψ : P.A.left ⟶ F.P₀.A.left) (AA : Over (Sp (𝓞 K''))) [GrpObj AA] [IsCommMonObj AA] (φ : P.A.left ⟶ AA.left) (MM : RigLB AA) (N : ℕ) (w : LB.Iso (MM.L.pull φ) (lbPow P.L N)) (r : ℕ) (b : Fin r → (lbPow P.L N).Sec) (v' : Fin F.P₀.g → (epsR K'' ⟶ P.A)) (x : Fin F.P₀.g → K'') (σ : K'' →+* ℂ), 1 ≤ N → F.IsHerm h → F.IsRho ρ → IsBC h h'' → GlobalTheory.IsPolFibre (algebraMap K K'') F.P₀ P ψ → IsModel w → (∀ k, GlobalTheory.IsVecOver (algebraMap K K'') ψ (F.v k) (v' k)) → IsLieBasis v' → ∃ (Q : Out.PolAV (Sp ℂ)) (ψσ : Q.A.left ⟶ P.A.left) (wσ : LB.Iso ((lbPow P.L N).pull ψσ) (lbPow Q.L N)) (s : Fin r → (lbPow Q.L N).Sec) (u : HolUnif Q.A Q.L F.P₀.g) (Hm : Matrix (Fin F.P₀.g) (Fin F.P₀.g) ℂ) (χ : u.Λ → ℂ) (ρ' : ℂ) (θ : Fin r → (Fin F.P₀.g → ℂ) → ℂ) (Fd : Set (Fin F.P₀.g → ℂ)) (yq : epsR ℂ ⟶ Q.A) (Y0 : Fin F.P₀.g → ℂ) (Ef : LinearMap.BilinForm ℤ u.Λ), GlobalTheory.IsPolFibre σ P Q ψσ ∧ wσ.IsGen ∧ (∀ a, SecMaps wσ (secPull (b a) ψσ) (s a)) ∧ u.IsAH Hm χ ∧ RigIs w σ wσ u ρ' ∧ (∀ a, u.IsFnPow N (s a) (θ a)) ∧ (∀ a, u.IsThetaFn Hm χ N (θ a)) ∧ IsAddFundamentalDomain u.Λ Fd volume ∧ GlobalTheory.IsVecOver σ ψσ (tanComb x v') yq ∧ u.IsDiff Y0 yq ∧ h''.nrm σ x = √(Real.pi * (hermForm Hm Y0 Y0).re) ∧ IsLeast {t | ∃ z ∈ u.Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} (ρ (σ.comp (algebraMap K K''))) ∧ (∀ a b : u.Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) ∧ Function.Bijective Ef ∧ ρ' ≠ 0 := by
  intro K _ _ F h ρ K'' _ _ _ h'' P ψ AA _ _ φ MM N w r b v' x σ _hN hH hR hBC hP hM hv' hL
  obtain ⟨Λ, Hm, W, ⟨Q, e, ψ₁, v₁, u, χ, hQ, hΛ, hAH, hv₁⟩, hHW⟩ := hH (σ.comp (algebraMap K K''))
  obtain ⟨ψσ, hcomp, hψσ⟩ := GlobalTheory.CM.EllComp.exists_isPolFibre_lift hP hQ
  have hwσ : LBIso ((lbPow P.L N).pull ψσ) (lbPow Q.L N) :=
    LBIso.trans (pull_isLB (GlobalTheory.isLB_lbPow P.isLB N) ψσ) (GlobalTheory.isLB_lbPow (pull_isLB P.isLB ψσ) N)
      (GlobalTheory.isLB_lbPow Q.isLB N) (GlobalTheory.lbIso_lbPow_pull P.isLB ψσ N).symm (GlobalTheory.lbIso_lbPow hψσ.2.2 N)
  obtain ⟨wσ, hwσg⟩ := hwσ
  choose sa hsa using fun a => GlobalTheory.exists_secMaps (pull_isLB (GlobalTheory.isLB_lbPow P.isLB N) ψσ)
    (GlobalTheory.isLB_lbPow Q.isLB N) wσ hwσg (secPull (b a) ψσ)
  choose θ hθ₁ hθ₂ using fun a => GlobalTheory.T.theta_function_section_power Q.A Q.L _ u Hm χ Q.isLB hAH N (sa a)
  obtain ⟨ρ', hρ', hρ'0⟩ := GlobalTheory.T.polarized_fibre_uniformization_model K'' P AA φ MM N w σ Q ψσ wσ _ u hM hψσ hwσg
  obtain ⟨Fd, hFd⟩ := GlobalTheory.KeyPow.exists_isAddFundamentalDomain u
  have hvv : ∀ k, GlobalTheory.IsVecOver σ ψσ (v' k) (v₁ k) := fun k =>
    GlobalTheory.CM.EllComp.isVecOver_cancel hP.2.1.1 hψσ.2.1.1 (hv' k) (by rw [hcomp]; exact (hv₁ k).1)
  obtain ⟨hy₁, hy₂⟩ := GlobalTheory.T.tangent_combination_vector_over K'' P Q σ ψσ F.P₀.g v' v₁ x F.P₀.g u W hψσ hL.1 hvv (fun k => (hv₁ k).2)
  have hn := GlobalTheory.T.base_change_height_norm_formula K K'' F.P₀.g F.P₀.g h h'' σ Hm W x hBC hHW
  obtain ⟨Λ₂, Hm₂, W₂, ⟨Q₂, e₂, ψ₂, v₂, u₂, χ₂, hQ₂, hΛ₂, hAH₂, -⟩, hleast⟩ := hR (σ.comp (algebraMap K K''))
  obtain ⟨T, hTΛ, hTH⟩ := GlobalTheory.T.uniformization_linear_equiv_unique K (σ.comp (algebraMap K K'')) F.P₀ Q Q₂ ψ₁ ψ₂ F.P₀.g u u₂ Hm Hm₂ χ χ₂ e e₂ hQ hQ₂ hAH hAH₂
  have hset : {t | ∃ z ∈ u.Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} =
      {t | ∃ z ∈ Λ₂, z ≠ 0 ∧ t = √(hermForm Hm₂ z z).re} := by
    ext t
    constructor
    · rintro ⟨z, hz, hz0, rfl⟩
      exact ⟨T z, hΛ₂ ▸ (hTΛ z).2 hz, fun h0 => hz0 (T.injective (h0.trans (map_zero T).symm)), by rw [hTH]⟩
    · rintro ⟨z, hz, hz0, rfl⟩
      refine ⟨T.symm z, (hTΛ _).1 (by rw [T.apply_symm_apply, hΛ₂]; exact hz), fun h0 => hz0 ?_, ?_⟩
      · rw [← T.apply_symm_apply z, h0, map_zero]
      · rw [← hTH, T.apply_symm_apply]
  have hEf : ∀ (Q : Out.PolAV (Sp ℂ)) (g : ℕ) (u : HolUnif Q.A Q.L g) (Hm : Matrix (Fin g) (Fin g) ℂ)
      (χ : u.Λ → ℂ), Q.g = g → u.IsAH Hm χ → ∃ Ef : LinearMap.BilinForm ℤ u.Λ,
        (∀ a b : u.Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) ∧ Function.Bijective Ef := by
    intro Q g u Hm χ e hA
    cases Q
    subst e
    exact (GlobalTheory.AnyUnif.tangent_and_unimodular GlobalTheory.thetaUnifAV_all _ u).2.2 Hm χ hA
  obtain ⟨Ef, hEf₁, hEf₂⟩ := hEf Q _ u Hm χ e hAH
  exact ⟨Q, ψσ, wσ, sa, u, Hm, χ, ρ', θ, Fd, _, _, Ef, hψσ, hwσg, hsa, hAH, hρ', hθ₁, hθ₂, hFd, hy₁, hy₂, hn,
    hset ▸ hleast, hEf₁, hEf₂, hρ'0⟩
end GlobalTheory.UnifAtPlace
