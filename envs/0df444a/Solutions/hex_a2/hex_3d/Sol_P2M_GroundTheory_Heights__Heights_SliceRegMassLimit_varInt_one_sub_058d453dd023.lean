-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_varInt_one_sub_058d453dd023
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:21.700856+00:00
-- url     : https://prove2.me/submissions/a2927494-7e48-4ed4-8419-2f67acf737d4

import Mathlib
import Definitions.hex_5a.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassLimit
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_9d.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_3f.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceComponents
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_45.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongRegularise
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_61.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassLimit
import Theorems.hex_00.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_chartDens_one_sub_d19d8f09b1b2
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_08.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ChartHomogenise_proof_a08065262b6f
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_65.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_ChartLocalOrder_proof_c02df12483c9
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_9e.hex_42.Thm_P2M_GroundTheory_Heights__Heights_DehomogOrd_proof_95c60a838754
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_c3.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FormIntSymm_proof_9a40e923f73c
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_1f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_proof_dfe9c2a6cf8c
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_97.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LocalMultOrd_proof_21316c672e2e
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_b8.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_SliceComponents_proof_b8a60b85d8c5
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb
import Theorems.hex_0a.hex_22.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_proof_e1b010564976
import Theorems.hex_b2.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SliceMassFinite_proof_bc4c1f25045e
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
import Theorems.hex_d2.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_abs_chartDens_le_0d8d1be60cc4
import Theorems.hex_bb.hex_85.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_proof_5f0bc402ccc8
import Theorems.hex_9c.hex_58.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_ringKrullDim_of_isFiniteProjection_d64b99b5e2d4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassLimit
namespace GroundTheory.Heights₂.Heights.SliceRegMassLimit
theorem _root_.solution (hCM : ChartMassCompact.Statement) {n k : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    {φ : Fin k → (Fin n → ℂ) → ℝ} {f : (Fin n → ℂ) → ℝ} (hJ : J.IsPrime)
    (hφ : ∀ i, SmoothNear (zeroSet J) (φ i)) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (h1 : ∀ A, IsFiniteProjection J A → Integrable (chartAbsDens J A (fun _ => 1) φ)) :
    varInt J k (fun x => 1 - f x) φ = varInt J k (fun _ => 1) φ - varInt J k f φ := by
  unfold varInt
  split_ifs with h
  · set A := h.choose
    have hA : IsFiniteProjection J A := h.choose_spec
    have hd := VarIntAdd.ringKrullDim_of_isFiniteProjection hA
    have hfin : ∀ y, (fibre J A y).Finite := fun y => (FibreBound.proof n k J A hJ hd hA y).2.1
    have hint : ∀ w : (Fin n → ℂ) → ℝ, Measurable w → Integrable (chartAbsDens J A w φ) →
        Integrable (chartDens J A w φ) := by
      intro w hw habs
      refine habs.mono' (SheetSumMeasurable.proof n k J A w φ hJ hd hA hw hφ).1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      exact VarIntAdd.abs_chartDens_le hfin w φ y
    unfold chartInt
    rw [chartDens_one_sub hfin]
    simp only [Pi.sub_apply]
    rw [integral_sub (hint _ measurable_const (h1 A hA))
      (hint f hf.continuous.measurable
        (hCM n k J A f φ hJ hd hA hf.continuous.continuousOn hφ (Or.inl hfc)))]
  · simp
end GroundTheory.Heights₂.Heights.SliceRegMassLimit
