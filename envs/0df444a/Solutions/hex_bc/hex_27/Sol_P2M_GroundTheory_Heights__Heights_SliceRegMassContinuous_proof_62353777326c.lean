-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_proof_62353777326c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:44:44.025353+00:00
-- url     : https://prove2.me/submissions/de6468b0-055f-4416-8fef-62a5dcc4dd4d

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
import Theorems.hex_20.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_nonneg_577eeb701de5
import Theorems.hex_30.hex_57.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_continuousAt_coef_b780427334e9
import Theorems.hex_07.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_maDens_sheet_6cb3c9a0f6fc
import Theorems.hex_a7.hex_52.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_exists_compare_4d203df68a4e
import Theorems.hex_71.hex_be.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_term_bound_325aab8cf6d8
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_0d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
import Theorems.hex_74.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_term_bound_3573df0163f5
import Theorems.hex_e9.hex_30.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_proof_e9b099c76968
import Theorems.hex_1e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_sheetSum_eq_sum_7191afe3cbd4
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_58.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HessCCompPluri_proof_738153eeeb36
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_measurable_sheetSum_0ce06e8414ea
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_43.hex_25.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_proof_4d56ac3fb060
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb
import Theorems.hex_0a.hex_22.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_proof_e1b010564976
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
import Theorems.hex_c3.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_vecCons_comp_613af14c7f72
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
namespace GroundTheory.Heights₂.Heights
namespace SliceRegMassContinuous
theorem _root_.solution (hM : SliceMassFinite.Statement) (hC : SheetFormCompare.Statement) :
    SliceRegMassContinuous.Statement := by
  classical
  intro n e h W F u' ℓ w C hW hF hℓ hw hwC
  obtain ⟨hprime, hdim, -⟩ := SliceIdeal.proof n (e + 1) W F ℓ hW hF hℓ
  have hmem : linForm ℓ - 1 ∈ W ⊔ Ideal.span {linForm ℓ - 1} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hx0 : ∀ x ∈ zeroSet (W ⊔ Ideal.span {linForm ℓ - 1}), x ≠ 0 := by
    rintro x hx rfl
    have := hx _ hmem
    simp [linForm] at this
  unfold varInt
  split_ifs with hA
  swap
  · exact continuousOn_const
  set A := hA.choose with hAdef
  have hAf : IsFiniteProjection (W ⊔ Ideal.span {linForm ℓ - 1}) A := hA.choose_spec
  have hint := hM n (e + 1) h _ ℓ A hprime hmem hdim hAf
  have hfin := IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hAf
  obtain ⟨K, -, hK⟩ := SliceRegMassContinuous.exists_compare hC h u' e
  intro ε₀ hε₀
  refine ContinuousAt.continuousWithinAt ?_
  unfold chartInt
  refine continuousAt_of_dominated (bound := fun y => C * (((ε₀ / 2)⁻¹ + ((ε₀ / 2) ^ 2)⁻¹) * K) *
      chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1) (fun _ x => Real.log (h.dualNorm x)) y)
    (Eventually.of_forall fun ε => (SheetSumMeasurable.measurable_sheetSum hAf (fun a b => a * b)
      (continuous_fst.mul continuous_snd).measurable hw _).aestronglyMeasurable) ?_ (hint.const_mul _) ?_
  · filter_upwards [Ioi_mem_nhds (half_lt_self hε₀)] with ε hε
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    unfold chartDens chartAbsDens
    rw [CutOffDominated.sheetSum_eq_sum _ (hfin y), CutOffDominated.sheetSum_eq_sum _ (hfin y), Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [Set.Finite.mem_toFinset] at hx
    split_ifs with hs
    · obtain ⟨U, hU, hyU, hsd, hsx, -, -⟩ := hs.choose_spec
      rw [show A *ᵥ x = y from hx.2] at hyU hsx
      have hsy : hs.choose y ≠ 0 := by rw [hsx]; exact hx0 x hx.1
      rw [vecCons_comp]
      exact SliceRegMassContinuous.term_bound h u' (half_pos hε₀) (le_of_lt hε) (hwC x) hU hyU hsd hsy
        (hK _ U y hU hyU hsd hsy)
    · simp
  · refine Eventually.of_forall fun y => ?_
    unfold chartDens
    simp only [CutOffDominated.sheetSum_eq_sum _ (hfin y)]
    refine tendsto_finsetSum _ fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    by_cases hs : ∃ s, IsSheetAt (W ⊔ Ideal.span {linForm ℓ - 1}) A x s
    · simp only [dif_pos hs]
      obtain ⟨U, hU, hyU, hsd, hsx, -, -⟩ := hs.choose_spec
      rw [show A *ᵥ x = y from hx.2] at hyU hsx
      have hsy : hs.choose y ≠ 0 := by rw [hsx]; exact hx0 x hx.1
      obtain ⟨ha, hb⟩ := SliceRegMassContinuous.continuousAt_coef
        (SliceRegMassContinuous.fsSq_nonneg h u' (hs.choose y)) hε₀
      have hc : ContinuousAt (fun ε => w x *
          (SliceRegMassContinuous.coefA (SliceRegMassContinuous.fsSq h u' (hs.choose y)) ε *
              ReciprocityTheory.AnForm.maDens (Fin.cons (SliceRegMassContinuous.fsSq h u' ∘ hs.choose)
                fun _ => (fun x => Real.log (h.dualNorm x)) ∘ hs.choose) y -
            SliceRegMassContinuous.coefB (SliceRegMassContinuous.fsSq h u' (hs.choose y)) ε *
              ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => SliceRegMassContinuous.fsSq h u' (hs.choose z) ^ 2 / 2)
                fun _ => (fun x => Real.log (h.dualNorm x)) ∘ hs.choose) y)) ε₀ :=
        continuousAt_const.mul ((ha.mul continuousAt_const).sub (hb.mul continuousAt_const))
      show ContinuousAt _ ε₀
      refine hc.congr ?_
      filter_upwards [Ioi_mem_nhds hε₀] with ε hε
      rw [vecCons_comp, SliceRegMassContinuous.maDens_sheet h u' hε _ hU hyU hsd hsy]
    · simp only [dif_neg hs]
      exact tendsto_const_nhds
end SliceRegMassContinuous
end GroundTheory.Heights₂.Heights
