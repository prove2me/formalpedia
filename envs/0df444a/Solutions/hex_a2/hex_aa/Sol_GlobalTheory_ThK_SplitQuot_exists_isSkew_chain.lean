-- Prove2me | solution 1 for GlobalTheory.ThK.SplitQuot.exists_isSkew_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:02:44.571417+00:00
-- url     : https://prove2.me/submissions/35eba3da-2713-4270-81b2-2eb7f19dccc0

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_05.hex_85.Thm_GlobalTheory_OneRep_Repr_zero
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_2d.hex_aa.Thm_GlobalTheory_T_skew_plane_gram_of_complement
import Theorems.hex_84.hex_c3.Thm_GlobalTheory_ThK_DescB_Nondeg_det_ne_zero_of_cartan
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.ThK.SplitQuot
theorem _root_.solution {B : Base F E} (hB : B.IsGood σ) {d d₁ p : ℕ} {W : Spc F E d} {r s : ℕ} (hW : W.IsSkew σ B r s)
    {H' : Plane E d d₁} {i₀ i₁ : ℕ} {sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j)}
    {pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))} (hH : H'.IsAdapted σ B W (sp 0) i₀ i₁)
    (hiso : ∀ i < p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) :
    ∀ j < p, ∃ (Z : Spc F E (d₁ - 2 * j)) (r₁ s₁ : ℕ), Z.J = (sp j).J ∧ Z.IsSkew σ B r₁ s₁ := by
  have hdet : ∀ j < p, (sp j).J.det ≠ 0 := fun j hj =>
    Nondeg.det_ne_zero_of_cartan B (sp j) (hiso j hj).2.2.2.2.2.2.1
  intro j
  induction j with
  | zero =>
    intro h0
    exact GlobalTheory.T.skew_plane_gram_of_complement F E σ B hB d d₁ W r s hW H' (sp 0).J hH.rank hH.xx hH.yy hH.xy hH.orth hH.gram (hdet 0 h0)
  | succ j ih =>
    intro hj
    obtain ⟨Z, r₁, s₁, e, hZ⟩ := ih (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hiso j (by omega)
    rw [← e] at h2 h3 h4 h5 h6
    exact GlobalTheory.T.skew_plane_gram_of_complement F E σ B hB _ _ Z r₁ s₁ hZ (pl j) (sp (j + 1)).J h1 h2 h3 h4 h5 h6 (hdet _ hj)
end GlobalTheory.ThK.SplitQuot
