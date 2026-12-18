-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.Nondeg.lev_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T05:03:54.519647+00:00
-- url     : https://prove2.me/submissions/e4947230-ef67-4327-8cfb-0c34cf64a600

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwist
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchIntegralScalar
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTwoLaws
import Definitions.hex_97.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExistsStatement
import Definitions.hex_77.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFormStatement
import Definitions.hex_d6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDetStatement
import Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBisStatement
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Theorems.hex_84.hex_c3.Thm_GlobalTheory_ThK_DescB_Nondeg_det_ne_zero_of_cartan
import Theorems.hex_bc.hex_07.Thm_GlobalTheory_ThK_DescB_Nondeg_alphaSpan_reg
import Theorems.hex_ab.hex_00.Thm_GlobalTheory_ThK_DescB_Nondeg_diffs_reg
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_d6.hex_79.Thm_GlobalTheory_CuspBlockLeft_sigma_sigma
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FinTrig_lev_zero
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_FrameTorus_sigma_sigma
import Theorems.hex_4d.hex_fb.Thm_GlobalTheory_GLp_OneLabel_cartan
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_e6.hex_03.Thm_GlobalTheory_LeviBlockCentre_sigma_sigma
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_Mem_Lift_DCalc_skew
import Theorems.hex_05.hex_85.Thm_GlobalTheory_OneRep_Repr_zero
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_fc.hex_52.Thm_GlobalTheory_T_hyperbolic_plane_complement_det
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_T_hyperbolic_plane_complement_form
import Theorems.hex_47.hex_cf.Thm_GlobalTheory_T_unipotent_haar_fundamental_domain_exists
import Theorems.hex_c3.hex_48.Thm_GlobalTheory_T_unipotent_quotient_unit_volume
import Theorems.hex_86.hex_65.Thm_GlobalTheory_ThK_DescB_NextStep_skew_sp
import Theorems.hex_b9.hex_f8.Thm_GlobalTheory_ThK_DescB_lev_succ
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_ThK_DescB_lev_zero
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_ThK_UnipDom_Inverse_sigma_sigma
import Theorems.hex_2d.hex_17.Thm_GlobalTheory_ThK_UnipDom_PlaneMat_sigma_sigma
import Theorems.hex_8d.hex_bc.Thm_GlobalTheory_ThK_UnipDom_PlaneRatC_sigma_sigma
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.Nondeg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DescB.Nondeg
theorem _root_.solution (hK : KP) {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} {R : RealMaps F a a'} {Rf : FinMaps F a a'} (hM : IsMatched B G X om om' R Rf)
    {d₁ : ℕ} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ} {sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j)}
    {pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))} (hH : H'.IsAdapted σ B G.W (sp 0) i₀ i₁)
    (hiso : ∀ i < G.p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) (c : ℂ)
    (h0 : BetaZero (sp 0) H' X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2) (Diffs B G X om om' R Rf c))
    (hj : ∀ j < G.p, BetaZero (sp (j + 1)) (pl j) X.α X.β ((a' : ℝ) / 2) (zb a j)
      (Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j)) :
    ∀ i < G.p, ∀ f ∈ Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) i,
      Continuous f ∧ ∀ γ ∈ ratU σ (sp i).J, ∀ x, f (γ * x) = f x := by
  have hT := hM.triple
  have hcm := hT.base.cm
  have hσ : ∀ x, σ (σ x) = x := GlobalTheory.SiegelSet.sigma_sigma hcm
  have hsk := NextStep.skew_sp hσ B hT.geo.hW.skew hH hiso
  intro i
  induction i with
  | zero =>
    intro hp f hf
    rw [lev_zero] at hf
    have hI := hiso 0 hp
    have hdet1 : (sp 0).J.det ≠ 0 := det_ne_zero_of_cartan B (sp 0) hI.2.2.2.2.2.2.1
    obtain ⟨M, hMc, hML, hMr⟩ := GlobalTheory.T.hyperbolic_plane_complement_form G.W (sp 0) H' hσ hT.geo.hW.skew hH.rank hH.xx hH.yy hH.xy hH.orth
      hH.gram hdet1
    have hcc := GlobalTheory.T.hyperbolic_plane_complement_det G.W (sp 0) H' hcm hT.geo.hW.skew hH.rank hH.xx hH.yy hH.xy hH.orth hH.gram
      (det_ne_zero_of_cartan B G.W hT.geo.hW.cartan) hdet1
    obtain ⟨μ, 𝓕, hμ, h𝓕, h1, -⟩ := GlobalTheory.T.unipotent_haar_fundamental_domain_exists F E σ B a a' G X om om' hK hT d₁ (sp 0) H' i₀ i₁ hH
    exact alphaSpan_reg H' _ _ _ _ _ _ hcc ⟨μ, 𝓕, hμ, h𝓕, h1⟩ M hMc hML hMr (diffs_reg hK hM c) h0 f hf
  | succ j ih =>
    intro hp f hf
    rw [lev_succ] at hf
    have hI := hiso j (by omega)
    have hdet0 := det_ne_zero_of_cartan B (sp j) hI.2.2.2.2.2.2.1
    have hdet1 := det_ne_zero_of_cartan B (sp (j + 1)) hI.2.2.2.2.2.2.2
    have hskj := hsk j (by omega)
    obtain ⟨M, hMc, hML, hMr⟩ := GlobalTheory.T.hyperbolic_plane_complement_form (sp j) (sp (j + 1)) (pl j) hσ hskj hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
      hI.2.2.2.2.1 hI.2.2.2.2.2.1 hdet1
    have hcc := GlobalTheory.T.hyperbolic_plane_complement_det (sp j) (sp (j + 1)) (pl j) hcm hskj hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
      hI.2.2.2.2.1 hI.2.2.2.2.2.1 hdet0 hdet1
    have hdom := GlobalTheory.T.unipotent_quotient_unit_volume F E σ B hT.base _ _ (sp j) (sp (j + 1)) (pl j) hskj hI
    exact alphaSpan_reg (pl j) _ _ _ _ _ _ hcc hdom M hMc hML hMr (ih (by omega)) (hj j (by omega)) f hf
end GlobalTheory.ThK.DescB.Nondeg
