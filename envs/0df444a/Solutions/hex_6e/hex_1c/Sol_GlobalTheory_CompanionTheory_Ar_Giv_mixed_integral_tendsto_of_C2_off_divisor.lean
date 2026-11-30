-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.mixed_integral_tendsto_of_C2_off_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:51:21.084816+00:00
-- url     : https://prove2.me/submissions/fce89522-a515-4738-aaa1-5ac57258a5c6

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_85.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBoundStatement
import Definitions.hex_dd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralRegularizedConvergenceStatement
import Definitions.hex_c2.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisor
import Theorems.hex_ae.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Conv_position_tail
import Theorems.hex_5d.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Conv_expand_on
import Theorems.hex_56.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Conv_mIntegrable_of_logBound
import Theorems.hex_43.hex_0a.Thm_GlobalTheory_T_mixed_integral_regularized_convergence
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_f4.hex_7b.Thm_ReciprocityTheory_AnForm_M_chi_le_one
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_7d.hex_8c.Thm_ReciprocityTheory_AnForm_M_locDens_nonneg_of_psh
import Theorems.hex_7c.hex_af.Thm_ReciprocityTheory_AnForm_M_mInt_eq_integralWith
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Conv GroundTheory.Heights₂.Heights.AnalyticLimit
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (R : GroundTheory.Heights₂.Heights.Regular.RegChartData A) (Θ : LocPot X), IsPotential A Θ → IsPosPot A Θ → ∀ (P : Fin e → LocPot X) (f : Fin e → X → ℝ) (fT : Fin e → ℝ → X → ℝ) (G : X → ℝ) (GT : ℝ → X → ℝ) (C : ℝ), (∀ i, IsPotential A (P i)) → (∀ i, A.SmoothOn R.Yo (f i)) → (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, A.Smooth (fT i t) ∧ IsPsh A (P i + LocPot.ofFun (fT i t) + Θ) ∧ ∀ x ∈ R.Yo, |fT i t x| ≤ C + C * Real.log (R.r x) ∧ fT i t x ≤ C) → (∀ i, ∀ j, ∀ K' ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' R.Yo, IsCompact K' → TendstoUniformlyOn (fun t => fT i t ∘ (A.chart j).symm) (f i ∘ (A.chart j).symm) (𝓝[>] 0) K' ∧ TendstoUniformlyOn (fun t => fderiv ℝ (fT i t ∘ (A.chart j).symm)) (fderiv ℝ (f i ∘ (A.chart j).symm)) (𝓝[>] 0) K' ∧ TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (fT i t ∘ (A.chart j).symm))) (fderiv ℝ (fderiv ℝ (f i ∘ (A.chart j).symm))) (𝓝[>] 0) K') → (∀ᶠ t in 𝓝[>] (0 : ℝ), @Measurable X ℝ (borel X) _ (R.Yo.indicator (GT t)) ∧ ∀ x ∈ R.Yo, |GT t x| ≤ C + C * Real.log (R.r x)) → (∀ K' ⊆ R.Yo, IsCompact K' → TendstoUniformlyOn GT G (𝓝[>] 0) K') → MIntegrable A (fun i => P i + LocPot.ofFun (f i)) G ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), MIntegrable A (fun i => P i + LocPot.ofFun (fT i t)) (GT t)) ∧ Tendsto (fun t => mInt A (fun i => P i + LocPot.ofFun (fT i t)) (GT t)) (𝓝[>] 0) (𝓝 (mInt A (fun i => P i + LocPot.ofFun (f i)) G)) := by
  intro e X _ _ _ A R Θ hΘ hΘp P f fT G GT C hP hf hfT hC hGT hGc
  obtain ⟨hYo, hnull, -, -⟩ := GlobalTheory.T.regular_chart_data_properties e X A R
  have hz : A.Smooth (0 : X → ℝ) := fun j => contDiffOn_const
  choose CE hCE using fun T => position_tail e X A R Θ hΘ hΘp P C hP T
  have hth : ∀ (T : Finset (Fin e)) i, IsPotential A (if i ∈ T then P i else LocPot.ofFun 0) := by
    intro T i
    split_ifs
    · exact hP i
    · exact isPotential_ofFun A _ hz
  have hph : ∀ (T : Finset (Fin e)) i, A.SmoothOn R.Yo (if i ∈ T then f i else 0) := by
    intro T i
    split_ifs
    · exact hf i
    · exact fun j => contDiffOn_const
  have hsm : ∀ t, (∀ i, A.Smooth (fT i t)) → ∀ (T : Finset (Fin e)) i,
      A.Smooth (if i ∈ T then fT i t else 0) := by
    intro t h T i
    split_ifs
    · exact h i
    · exact hz
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ T : Finset (Fin e),
      (∀ i, A.Smooth (if i ∈ T then fT i t else 0)) ∧
      (∀ i, IsPsh A ((if i ∈ T then P i else LocPot.ofFun 0) +
        LocPot.ofFun (if i ∈ T then fT i t else 0) + Θ)) ∧
      TailLogBound A R.Yo R.r (fun i => (if i ∈ T then P i else LocPot.ofFun 0) +
        LocPot.ofFun (if i ∈ T then fT i t else 0) + Θ) (CE T) := by
    filter_upwards [hfT] with t ht T
    have h := hCE T (fun i => fT i t) (fun i => (ht i).1) (fun i => (ht i).2.1)
      (fun i x hx => (ht i).2.2 x hx)
    exact ⟨hsm t (fun i => (ht i).1) T, h.1, h.2⟩
  have hC2 : ∀ (T : Finset (Fin e)) i j, ∀ K' ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' R.Yo,
      IsCompact K' → TendstoUniformlyOn
        (fun t => fderiv ℝ (fderiv ℝ ((if i ∈ T then fT i t else 0) ∘ (A.chart j).symm)))
        (fderiv ℝ (fderiv ℝ ((if i ∈ T then f i else 0) ∘ (A.chart j).symm))) (𝓝[>] 0) K' := by
    intro T i j K' hK' hKc
    by_cases hi : i ∈ T
    · simp only [hi, if_true]
      exact (hC i j K' hK' hKc).2.2
    · simp only [hi, if_false]
      exact Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun t y _ => by simpa using hε
  have term := fun T : Finset (Fin e) => GlobalTheory.T.mixed_integral_regularized_convergence e X A R Θ
    (fun i => if i ∈ T then P i else LocPot.ofFun 0) (fun i => if i ∈ T then f i else 0)
    (fun i t => if i ∈ T then fT i t else 0) G GT C (CE T) hΘ (hth T) (hph T)
    (hev.mono fun t h => h T) (hC2 T) hGT hGc
  refine ⟨?_, ?_, ?_⟩
  · intro j K hK hKc
    letI : MeasurableSpace X := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    have hcl : IsClosed ((A.chart j).symm '' K) :=
      (hKc.image_of_continuousOn ((A.chart j).continuousOn_symm.mono hK)).isClosed
    have hcm : @Measurable X ℝ (borel X) _ (((A.chart j).symm '' K).indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator hcl.measurableSet
    have hc01 : ∀ x, 0 ≤ ((A.chart j).symm '' K).indicator (fun _ => (1 : ℝ)) x ∧
        ((A.chart j).symm '' K).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      intro x
      by_cases hx : x ∈ (A.chart j).symm '' K
      · simp [hx]
      · simp [hx]
    have hcin : ∀ y ∈ K, ((A.chart j).symm '' K).indicator (fun _ => (1 : ℝ)) ((A.chart j).symm y) = 1 :=
      fun y hy => Set.indicator_of_mem (Set.mem_image_of_mem _ hy) _
    have hcout : ∀ y ∈ (A.chart j).target, y ∉ K →
        ((A.chart j).symm '' K).indicator (fun _ => (1 : ℝ)) ((A.chart j).symm y) = 0 := by
      intro y hy hyK
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨y', hy', he⟩
      exact hyK (((A.chart j).symm.injOn (hK hy') hy he) ▸ hy')
    refine (expand_on A R.Yo hYo hnull P f Θ hP hΘ hf j K hKc.measurableSet hK
      (fun y => G ((A.chart j).symm y)) fun T => ?_).1
    have h := (term T j K _ hK hKc hcm hc01 hcout).1
    exact (h.mono_set hK).congr_fun (fun y hy => by simp only [hcin y hy, one_mul]) hKc.measurableSet
  · filter_upwards [hfT, hGT, hev] with t ht hg hevt
    intro j K hK hKc
    refine (expand_on A R.Yo hYo hnull P (fun i => fT i t) Θ hP hΘ
      (fun i k => ((ht i).1 k).mono fun y hy => ⟨hy.1, trivial⟩) j K hKc.measurableSet hK
      (fun y => GT t ((A.chart j).symm y)) fun T => ?_).1
    have hpot : ∀ i, IsPotential A ((if i ∈ T then P i else LocPot.ofFun 0) +
        LocPot.ofFun (if i ∈ T then fT i t else 0) + Θ) := fun i =>
      isPotentialAdd A _ _ (isPotentialAdd A _ _ (hth T i)
        (isPotential_ofFun A _ ((hevt T).1 i))) hΘ
    exact mIntegrable_of_logBound A R _ (CE T) C (GT t) hpot
      (fun k y hy _ => locDens_nonneg_of_psh A _ hpot (hevt T).2.1 k hy) (hevt T).2.2 hg.1 hg.2
      j K hK hKc
  · have hne : Nonempty (ChartPartition A) := existsPartition A
    simp_rw [mInt_eq_integralWith A _ hne]
    unfold integralWith
    refine tendsto_finset_sum _ fun j _ => ?_
    letI : MeasurableSpace X := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    have hSc : IsCompact ((A.chart j) '' tsupport (hne.some.χ j)) :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn
        ((A.chart j).continuousOn.mono (hne.some.tsupport_subset j))
    have hSt : (A.chart j) '' tsupport (hne.some.χ j) ⊆ (A.chart j).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact (A.chart j).map_source (hne.some.tsupport_subset j hx)
    have hcm : @Measurable X ℝ (borel X) _ (hne.some.χ j) :=
      (ReciprocityTheory.AnForm.M.PLAux.smooth_continuous (hne.some.smooth j)).measurable
    have hc01 : ∀ x, 0 ≤ hne.some.χ j x ∧ hne.some.χ j x ≤ 1 :=
      fun x => ⟨hne.some.nonneg j x, chi_le_one _ j x⟩
    have hcout : ∀ y ∈ (A.chart j).target, y ∉ (A.chart j) '' tsupport (hne.some.χ j) →
        hne.some.χ j ((A.chart j).symm y) = 0 := by
      intro y hy hyS
      have : (A.chart j).symm y ∉ tsupport (hne.some.χ j) := fun h =>
        hyS ⟨_, h, (A.chart j).right_inv hy⟩
      exact image_eq_zero_of_notMem_tsupport this
    have hterm := fun T : Finset (Fin e) => term T j _ _ hSt hSc hcm hc01 hcout
    have hTm := (A.chart j).open_target.measurableSet
    have hlim := (expand_on A R.Yo hYo hnull P f Θ hP hΘ hf j (A.chart j).target hTm subset_rfl
      (fun y => hne.some.χ j ((A.chart j).symm y) * G ((A.chart j).symm y))
      fun T => (hterm T).1).2
    have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∫ y in (A.chart j).target,
        hne.some.χ j ((A.chart j).symm y) * GT t ((A.chart j).symm y) *
          locDens A (fun i => P i + LocPot.ofFun (fT i t)) j y =
        ∑ T : Finset (Fin e), (-1 : ℝ) ^ (e - T.card) * ∫ y in (A.chart j).target,
          hne.some.χ j ((A.chart j).symm y) * GT t ((A.chart j).symm y) * locDens A (fun i =>
            (if i ∈ T then P i else LocPot.ofFun 0) +
              LocPot.ofFun (if i ∈ T then fT i t else 0) + Θ) j y := by
      filter_upwards [hfT, eventually_all.2 fun T => (hterm T).2.1] with t ht hI
      exact (expand_on A R.Yo hYo hnull P (fun i => fT i t) Θ hP hΘ
        (fun i k => ((ht i).1 k).mono fun y hy => ⟨hy.1, trivial⟩) j (A.chart j).target hTm subset_rfl
        (fun y => hne.some.χ j ((A.chart j).symm y) * GT t ((A.chart j).symm y)) hI).2
    rw [hlim]
    refine Tendsto.congr' (hfin.mono fun t h => h.symm) ?_
    exact tendsto_finset_sum _ fun T _ => ((hterm T).2.2).const_mul _
end GlobalTheory.CompanionTheory.Ar.Giv
