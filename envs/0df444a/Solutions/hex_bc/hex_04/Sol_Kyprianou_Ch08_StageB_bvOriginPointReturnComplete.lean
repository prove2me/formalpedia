-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvOriginPointReturnComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:53.949877+00:00
-- url     : https://prove2.me/submissions/f22665f8-7610-4f2c-bb4c-6b5941953cfe

import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_bd.hex_3c.Thm_Kyprianou_Ch08_StageB_sourceBVHasPositivePhysicalDrift
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Theorems.hex_8b.hex_4f.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_full_levy_sfinite
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_91.hex_dd.Thm_AvramDividend_Classical_avram_bv_residual9_isLevyProcess_of_ae_time_sections
import Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch08_StageB_sourceCriticalEsscherSlope
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_a6.hex_ee.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeDeficitProductComplete
import Theorems.hex_f4.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageLIntegralActual
import Theorems.hex_6a.hex_6e.Thm_Kyprianou_Ch08_StageB_bvActualDiscountedReturnPayoff
import Theorems.hex_87.hex_22.Thm_Kyprianou_Ch08_StageB_bvZeroReserveAllTimeRuinPayoff
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_35.hex_81.Thm_Kyprianou_Ch08_StageB_bvExponentNegativeDeficitEveryNonnegative
import Theorems.hex_8b.hex_00.Thm_Kyprianou_Ch08_StageB_bvTiltedFirstMomentFromRightSlope
import Theorems.hex_48.hex_76.Thm_Kyprianou_Ch08_StageB_discountedPointIntegrableComplete
import Mathlib.Tactic.FieldSimp

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- Exact bounded-variation origin case of Exercise 8.7(iv) on a
    complete probability space, for every nonnegative discount. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (p : ℝ) (hp : 0 ≤ p)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    Integrable (fun w => discountedAt p (hitNegative D.X 0 w)) P ∧
      (∫ w, discountedAt p (hitNegative D.X 0 w) ∂P) =
        1-selectedRightSlope ψ (Phi ψ p) / bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by
  classical
  obtain ⟨F,A,hA,hAc,hAσ,hAν,hAψ⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  have hABV : A.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,HasBoundedVariationTriplet,hAσ,hAν] using hBV
  let c := Phi ψ p
  let s := selectedRightSlope ψ c
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  have hd : 0 < d := sourceBVHasPositivePhysicalDrift P D ψ hψ hBV
  have hAd : A.drift = d := by
    simp only [SpectrallyNegativeLevy.drift,d,bvDrift,neg_neg,hAc,hAν]
  haveI : SFinite A.ν := avram_p2_e_compensator_original_full_levy_sfinite A
  obtain ⟨hJ,hL⟩ := originalReserveAndGenuineLeftLimitMeasurable A
  have hLm : Measurable (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => A.X u p.2) p.1) :=
    hL.mono (avram_p3_b_bvjump_original_predictable_le_product_space F) le_rfl
  have hCadlag (w : Ω) : IsCadlag (fun t => A.X t w) := by
    intro t
    refine ⟨A.rightCont w t,?_⟩
    by_cases ht : t = 0
    · subst t
      exact ⟨0,by simp [Iio_bot]⟩
    · exact A.leftLim w t (pos_iff_ne_zero.mpr ht)
  have hLevy : IsLevyProcess A.X P :=
    avram_bv_residual9_isLevyProcess_of_ae_time_sections D.X A.X D.levy A.X_zero
      (fun _ => A.adapted.measurable) (ae_of_all P hCadlag) (fun t => hA.mono fun _ he => he t)
  have hc : 0 ≤ c := ((sourceUpperPassageTransformV1 Ω P D ψ hψ).1 p hp).1.2.1.1
  have hSlope : Tendsto (fun h : ℝ => (ψ (c+h)-ψ c)/h) (𝓝[>] 0) (𝓝 s) :=
    Classical.epsilon_spec (sourceCriticalEsscherSlope Ω P D ψ hψ p hp).1
  have hASlope : Tendsto (fun h : ℝ => (A.ψ (c+h)-A.ψ c)/h) (𝓝[>] 0) (𝓝 s) := by
    apply hSlope.congr'
    filter_upwards [show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin] with h hh
    change (ψ (c+h)-ψ c)/h = (A.ψ (c+h)-A.ψ c)/h
    rw [hAψ (c+h) (add_nonneg hc hh.le), hAψ c hc]
  have hMom := bvTiltedFirstMomentFromRightSlope A.ν A.ψ A.drift c s hc
    (bvExponentNegativeDeficitEveryNonnegative A hABV) hASlope
  rw [hAd] at hMom
  obtain ⟨hτ,hLaw⟩ := strictLowerStoppedTimeDeficitProductComplete P A.X hLevy hJ A.rightCont 0
  let τ := tauMinus A.X 0
  let E : Set Ω := {w | τ w ≠ ⊤}
  let R : Ω → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (Real.exp (-p * (((τ w).untopD 0 : ℝ≥0) : ℝ) +
      c * A.X ((τ w).untopD 0) w))
  have hEm : MeasurableSet E := (hτ (measurableSet_singleton ⊤)).compl
  have hPoint := bvActualDiscountedReturnPayoff P A hABV (hAd.symm ▸ hd) D hA hJ hLm p c
    hτ hLaw (fun z hz => sourceUpperPassageLIntegralActual P A D hA ψ hψ p z hp hz)
  have hSurv := (strictRuinClockMeasurableAndPredictableSurvival F A.X A.adapted A.rightCont).2.2
  have hRuin := bvZeroReserveAllTimeRuinPayoff P A hABV (hAd.symm ▸ hd) D hBV hA hAν hJ
    ψ W hψ hW p hp hτ hL hSurv
  have hInd : (∫⁻ w in E, R w ∂P) = ∫⁻ w, (if τ w = ⊤ then 0 else R w) ∂P := by
    rw [← lintegral_indicator hEm]
    apply lintegral_congr
    intro w
    by_cases hw : τ w = ⊤
    · rw [Set.indicator_of_notMem (show w ∉ E from not_not.mpr hw), if_pos hw]
    · rw [Set.indicator_of_mem (show w ∈ E from hw), if_neg hw]
  have hMomD : (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c*z)) *
      ENNReal.ofReal (-z) ∂D.triplet.levyMeasure) = ENNReal.ofReal (d-s) := by
    rw [← hAν]
    exact hMom.2
  have hEq : (∫⁻ w, ENNReal.ofReal (discountedAt p (hitNegative D.X 0 w)) ∂P) =
      ENNReal.ofReal (1-s/d) := by
    change (∫⁻ w, ENNReal.ofReal (discountedAt p (hitNegative D.X 0 w)) ∂P) =
      _ at hPoint
    change (∫⁻ w, (if τ w = ⊤ then 0 else R w) ∂P) = ENNReal.ofReal d⁻¹ *
      ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c*z)) *
        ENNReal.ofReal (-z) ∂D.triplet.levyMeasure at hRuin
    rw [hPoint,hInd,hRuin,hMomD,← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    congr 1
    field_simp [hd.ne']
  have hDM (t : ℝ≥0) : Measurable (D.X t) := by
    have ha : AEMeasurable (A.X t) P := A.adapted.measurable.aemeasurable
    exact (ha.congr (hA.mono fun w he => he t)).nullMeasurable.measurable_of_complete
  have hI := discountedPointIntegrableComplete P D.X D.levy hDM p 0 hp
  have hNN : ∀ᵐ w ∂P, 0 ≤ discountedAt p (hitNegative D.X 0 w) := by
    exact Eventually.of_forall fun w => by
      cases h : hitNegative D.X 0 w <;> simp [discountedAt,Real.exp_nonneg]
  refine ⟨hI,?_⟩
  have hpos : 0 ≤ 1-s/d := by
    rw [show 1-s/d = (d-s)/d by field_simp [hd.ne']]
    exact div_nonneg hMom.1 hd.le
  rw [integral_eq_lintegral_of_nonneg_ae hNN hI.aestronglyMeasurable,hEq,ENNReal.toReal_ofReal hpos]
