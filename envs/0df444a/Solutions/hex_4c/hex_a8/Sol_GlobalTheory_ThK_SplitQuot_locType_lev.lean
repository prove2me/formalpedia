-- Prove2me | solution 1 for GlobalTheory.ThK.SplitQuot.locType_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:07:35.511565+00:00
-- url     : https://prove2.me/submissions/a23f1020-0863-43ba-8065-30ea6da99f0a

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalRealPlaceScalingStatement
import Definitions.hex_70.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidueStatement
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalSphericalValue
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_e1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryAction
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryActionStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_48.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocalStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExistsStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_e2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticHermitianSkewStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomainStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensorsStatement
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_2c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIrreducibleAdmissibleStatement
import Definitions.hex_e6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimensionStatement
import Definitions.hex_d8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroInvariantTrilinearForm
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSubmoduleInImageSpanStatement
import Definitions.hex_65.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneGramOfComplementStatement
import Definitions.hex_32.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionFactorizesAlmostAllStatement
import Definitions.hex_26.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorSchwartzBruhatStatement
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerAdaptedPlanesThird
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_ThK_SplitQuot_notRealPow_good
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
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
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e6.hex_03.Thm_GlobalTheory_LeviBlockCentre_sigma_sigma
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_Mem_Lift_DCalc_skew
import Theorems.hex_05.hex_85.Thm_GlobalTheory_OneRep_Repr_zero
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8d.hex_d4.Thm_GlobalTheory_PlaneSkew_sigma_sigma
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_0f.hex_8a.Thm_GlobalTheory_SplitUnitLift_isUnit_det_of_cartan
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7c.hex_4f.Thm_GlobalTheory_T_hecke_hyperbolic_plane_residue
import Theorems.hex_c8.hex_21.Thm_GlobalTheory_T_matched_local_real_place_scaling
import Theorems.hex_86.hex_65.Thm_GlobalTheory_ThK_DescB_NextStep_skew_sp
import Theorems.hex_ab.hex_00.Thm_GlobalTheory_ThK_DescB_Nondeg_diffs_reg
import Theorems.hex_6f.hex_1e.Thm_GlobalTheory_ThK_DescB_Nondeg_lev_reg
import Theorems.hex_b9.hex_f8.Thm_GlobalTheory_ThK_DescB_lev_succ
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_ThK_DescB_lev_zero
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_ThK_UnipDom_Inverse_sigma_sigma
import Theorems.hex_2d.hex_17.Thm_GlobalTheory_ThK_UnipDom_PlaneMat_sigma_sigma
import Theorems.hex_8d.hex_bc.Thm_GlobalTheory_ThK_UnipDom_PlaneRatC_sigma_sigma
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.LiftConst
open GlobalTheory.ThK.SplitInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitQuot
open GlobalTheory.SplitUnitLift GlobalTheory.LocTypeGood
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.ThK.SplitQuot
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → 1 ≤ G.q →
    ∀ (d₁ : ℕ) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
      (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))), H'.IsAdapted σ B G.W (sp 0) i₀ i₁ →
      (∀ i < G.p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) → ∀ c : ℂ,
      BetaZero (sp 0) H' X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2) (Diffs B G X om om' R Rf c) →
      (∀ j < G.p, BetaZero (sp (j + 1)) (pl j) X.α X.β ((a' : ℝ) / 2) (zb a j) (Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j)) →
      ∀ i < G.p, ∀ (v : Pl F), X.Good v → ∀ (τ : E →ₐ[F] Fv F v) (hcm : IsCMExt F E σ) (ε : F)
        (herm : ∀ k l, σ ((sp i).J l k) = algebraMap F E ε * (sp i).J k l) (hJ : IsUnit ((sp i).J.map τ).det)
        (e : Fin (a - 2 * (i + 1) + a') ≃ Fin (d₁ - 2 * i)),
        ∀ f ∈ Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) i,
          HasLocType hcm τ (sp i).J ε herm hJ e (chrW X.α τ) (chrW X.β τ) f := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM _hq d₁ H' i₀ i₁ sp pl hH hiso c h0 hj i hi v hv τ hcm ε herm hJ e f hf
  have hT := hM.triple
  have hσ : ∀ x, σ (σ x) = x := GlobalTheory.SiegelSet.sigma_sigma hT.base.cm
  have hsk := GlobalTheory.ThK.DescB.NextStep.skew_sp (p := G.p) hσ B hT.geo.hW.skew hH hiso
  have hgen := notRealPow_good F E σ B a a' G X om om' hT v hv τ
  have hreg := GlobalTheory.ThK.DescB.Nondeg.lev_reg hK hM hH hiso c h0 hj
  have hdreg := GlobalTheory.ThK.DescB.Nondeg.diffs_reg hK hM c
  have hrank : a + a' = d₁ + 2 := hH.rank
  let w0 := Classical.arbitrary (InfinitePlace F)
  have hJW : IsUnit (G.W.J.map τ).det :=
    isUnit_det_of_cartan G.W.J τ (B.emb w0).1 Complex.I Complex.I_ne_zero _ (hT.geo.hW.cartan w0)
  have hermW : ∀ k l, σ (G.W.J l k) = algebraMap F E (-1) * G.W.J k l := fun k l => by
    rw [hT.geo.hW.skew k l, map_neg, map_one, neg_one_mul]
  have hJsp : ∀ j < G.p, IsUnit (((sp j).J).map τ).det := fun j hj' =>
    isUnit_det_of_cartan (sp j).J τ (B.emb w0).1 Complex.I Complex.I_ne_zero _ ((hiso j hj').2.2.2.2.2.2.1 w0)
  have hermSp : ∀ j ≤ G.p, ∀ k l, σ ((sp j).J l k) = algebraMap F E (-1) * (sp j).J k l := fun j hj' k l => by
    rw [hsk j hj' k l, map_neg, map_one, neg_one_mul]
  suffices P : ∀ j, j < G.p → ∀ g ∈ Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j, ∀ x, x + 2 * (j + 1) = a →
      ∀ (ε : F) (herm : ∀ k l, σ ((sp j).J l k) = algebraMap F E ε * (sp j).J k l) (hJ : IsUnit ((sp j).J.map τ).det)
        (e : Fin (x + a') ≃ Fin (d₁ - 2 * j)), HasLocType hcm τ (sp j).J ε herm hJ e (chrW X.α τ) (chrW X.β τ) g by
    have hbig : 2 * (G.p + G.q) + 1 < (a - a') / 2 := hT.geo.eBig
    exact P i hi f hf (a - 2 * (i + 1)) (by omega) ε herm hJ e
  have hbig : 2 * (G.p + G.q) + 1 < (a - a') / 2 := hT.geo.eBig
  intro j
  induction j with
  | zero =>
    intro _ g hg x hx ε₁ herm₁ hJ₁ e₁
    have hzb : ((a : ℝ) / 2) = (((x + 2 : ℕ) : ℝ) / 2) := by
      rw [← hx] <;> push_cast <;> ring
    rw [lev_zero, hzb] at hg
    have eW : Fin (x + 2 + a') ≃ Fin (a + a') := finCongr (by omega)
    exact GlobalTheory.T.hecke_hyperbolic_plane_residue hK F E σ hcm X.α X.β v τ hgen hT.chars.heckeα hT.chars.heckeβ a' hT.chars.resα (a + a') (d₁ - 2 * 0) G.W (sp 0) H' (by omega) hH.xx hH.yy hH.xy hH.orth hH.gram
      (-1) hermW hJW ε₁ herm₁ hJ₁ x a' eW e₁ (finK σ G.W B.emb) (Diffs B G X om om' R Rf c) hdreg
      (fun f hf => GlobalTheory.T.matched_local_real_place_scaling hK F E σ B a a' G X om om' R Rf hM c v hv τ hcm (-1) hermW hJW (x + 2) (by omega) eW f hf) g hg
  | succ j ih =>
    intro hj1 g hg x hx ε₁ herm₁ hJ₁ e₁
    have hI := hiso j (by omega)
    have hzb : zb a j = (((x + 2 : ℕ) : ℝ) / 2) := by
      unfold zb; rw [← hx] <;> push_cast <;> ring
    rw [lev_succ, hzb] at hg
    have eW : Fin (x + 2 + a') ≃ Fin (d₁ - 2 * j) := finCongr (by omega)
    exact GlobalTheory.T.hecke_hyperbolic_plane_residue hK F E σ hcm X.α X.β v τ hgen hT.chars.heckeα hT.chars.heckeβ a' hT.chars.resα (d₁ - 2 * j) (d₁ - 2 * (j + 1)) (sp j) (sp (j + 1)) (pl j) hI.1 hI.2.1 hI.2.2.1
      hI.2.2.2.1 hI.2.2.2.2.1 hI.2.2.2.2.2.1 (-1) (hermSp j (by omega)) (hJsp j (by omega)) ε₁ herm₁ hJ₁ x a' eW e₁
      (finK σ (sp j) B.emb) (Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j) (hreg j (by omega))
      (fun f hf => ih (by omega) f hf (x + 2) (by omega) (-1) (hermSp j (by omega)) (hJsp j (by omega)) eW) g hg
end GlobalTheory.ThK.SplitQuot
