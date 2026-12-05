-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceExercise84ReverseV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:07:38.474593+00:00
-- url     : https://prove2.me/submissions/d3101dd8-ff83-49ff-81c2-b6d177203011

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_9d.hex_8e.Thm_Kyprianou_Ch08_StageB_sourceBVStrictlySubcriticalTailV1
import Theorems.hex_1c.hex_2c.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_ii_v3
import Theorems.hex_18.hex_a4.Thm_Kyprianou_Ch08_StageB_negativeTailContinuousIffAtomlessV1
import Theorems.hex_0f.hex_5c.Thm_Kyprianou_Ch08_StageB_descendingRenewalMeasureFiniteLaplaceV1
import Theorems.hex_5d.hex_9e.Thm_Kyprianou_Ch08_StageB_descendingRenewalSeriesBothTransformsV1
import Theorems.hex_2c.hex_86.Thm_Kyprianou_Ch08_StageB_positiveScaleMeasureDensityOfContDiffOneV1
import Theorems.hex_f5.hex_a6.Thm_Kyprianou_Ch08_StageB_geometricScaleRenewalStepV1
import Theorems.hex_7f.hex_df.Thm_Kyprianou_Ch08_StageB_kernelContinuousOfRenewalDensityEquationV1
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hup : DriftsToPositiveInfinity P D.X)
    (hDiff : ContDiffOn ℝ 1 (W 0) (Ioi (0 : ℝ))) :
    HasAtomlessNegativeLevyMeasure D.triplet.levyMeasure := by
  let j := D.triplet.levyMeasure
  let d := bvDrift (-D.triplet.drift) j
  let K := descendingJumpTail j
  let ν := descendingRenewalMeasure j d
  let κ := (Ioi (0 : ℝ)).indicator (fun x : ℝ => d⁻¹ * K x)
  let M := measureConvolvePow ν
  obtain ⟨hKI, hd, hρlt⟩ := sourceBVStrictlySubcriticalTailV1 Ω P D hBV hup
  change IntegrableOn K (Ioi 0) volume at hKI
  change 0 < d at hd
  have hd0 : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hKpos (x : ℝ) : 0 ≤ K x := ENNReal.toReal_nonneg
  have hfin (a : ℝ) (ha : a < 0) : j (Iic a) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (D.triplet.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top (neg_pos.mpr ha)).ne ?_
    apply measure_mono
    intro x hx
    have hxa : x ≤ a := hx
    change -a ≤ |x|
    rw [abs_of_neg (hxa.trans_lt ha)]
    exact neg_le_neg hxa
  have hκeq (x : ℝ) (hx : x ∈ Ioi 0) : κ x = d⁻¹ * K x :=
    indicator_of_mem hx _
  have hκzero (x : ℝ) (hx : x ≤ 0) : κ x = 0 :=
    indicator_of_notMem (show x ∉ Ioi 0 from not_lt.mpr hx) _
  have hκpos (x : ℝ) : 0 ≤ κ x := by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [hκeq x hx]
      exact mul_nonneg hd0 (hKpos x)
    · rw [hκzero x (le_of_not_gt hx)]
  have hmK : Measurable K := by
    apply Measurable.ennreal_toReal
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (Iio_subset_Iio (neg_le_neg hab))
  have hκm : Measurable κ := (measurable_const.mul hmK).indicator measurableSet_Ioi
  have hκanti : AntitoneOn κ (Ioi 0) := by
    intro a ha b hb hab
    rw [hκeq a ha, hκeq b hb]
    apply mul_le_mul_of_nonneg_left _ hd0
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top (hfin (-a) (neg_neg_of_pos ha)) (measure_mono Iio_subset_Iic_self))
      (measure_mono (Iio_subset_Iio (neg_le_neg hab)))
  have hνeq : ν = volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x)) := by
    change descendingRenewalMeasure j d = _
    unfold descendingRenewalMeasure
    rw [← withDensity_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx, hκeq x hx]
    · rw [indicator_of_notMem hx, hκzero x (le_of_not_gt hx), ENNReal.ofReal_zero]
  obtain ⟨m, hm, _hlap, hsum⟩ := part_exercise8_3_ii_v3 Ω P D ψ W hψ hBV hup hW

  have hκi : Integrable κ volume := (integrable_indicator_iff measurableSet_Ioi).2 (hKI.const_mul d⁻¹)
  obtain ⟨hνsupp, hνac, hνgap, _⟩ := descendingRenewalMeasureFiniteLaplaceV1 j d hd hKI hρlt
  haveI : IsFiniteMeasure ν := ⟨hνgap.trans ENNReal.one_lt_top⟩
  haveI hMSF : ∀ n, SFinite (M n) := by
    intro n
    induction n with
    | zero =>
      change SFinite (Measure.dirac (0 : ℝ))
      infer_instance
    | succ n ih =>
      letI : SFinite (M n) := ih
      change SFinite (ν.conv (M n))
      infer_instance
  have hνClosed : ν (Iic (0 : ℝ)) = 0 := by
    rw [hνeq, withDensity_apply _ measurableSet_Iic]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iic] with x hx
    change ENNReal.ofReal (κ x) = 0
    rw [hκzero x hx, ENNReal.ofReal_zero]
  obtain ⟨G, hGfinite, hGsupp, _, hGsum, _⟩ :=
    descendingRenewalSeriesBothTransformsV1 ν hνsupp hνac hνgap
  haveI : IsFiniteMeasure G := ⟨hGfinite.lt_top⟩
  have hGeq : G = Measure.sum M := by
    ext A hA
    rw [hGsum A hA, Measure.sum_apply M hA]
  let c := ENNReal.ofReal d⁻¹
  have hMeq : m = c • G := by
    ext A hA
    rw [hsum A hA, Measure.smul_apply, hGsum A hA]
    rfl
  haveI : IsFiniteMeasure m := ⟨by
    rw [hMeq, Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGfinite.lt_top⟩
  have hStep := geometricScaleRenewalStepV1 ν G M rfl (fun _ => rfl) hGeq hνClosed hGsupp c
  let f := (Ioi (0 : ℝ)).indicator (deriv (W 0))
  have hW0 := hW 0 le_rfl
  obtain ⟨hfpos, hfi, hfd⟩ := positiveScaleMeasureDensityOfContDiffOneV1
    (W 0) m hW0.2.2.2.1 hW0.2.2.2.2.1 hDiff hm.2.2
  have hfzero (x : ℝ) (hx : x ≤ 0) : f x = 0 :=
    indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx) _
  have hfm : Measurable f := (measurable_deriv (W 0)).indicator measurableSet_Ioi
  have hFcont : ContinuousOn f (Ioi (0 : ℝ)) :=
    (hDiff.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).congr (fun _ h => indicator_of_mem h _)
  have hRule : (volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      c • volume.withDensity (fun x => ENNReal.ofReal (κ x)) +
      (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv
        (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
    have heqM : m = c • Measure.dirac (0 : ℝ) + m.restrict (Ioi (0 : ℝ)) := by
      simpa only [hMeq] using hStep.2
    have hh : m.restrict (Ioi (0 : ℝ)) = ν.conv m := by
      simpa only [hMeq] using hStep.1
    change m.restrict (Ioi (0 : ℝ)) = volume.withDensity (fun x => ENNReal.ofReal (f x)) at hfd
    calc
      _ = m.restrict (Ioi (0 : ℝ)) := hfd.symm
      _ = ν.conv m := hh
      _ = ν.conv (c • Measure.dirac (0 : ℝ) + m.restrict (Ioi (0 : ℝ))) :=
        congrArg (fun μ : Measure ℝ => ν.conv μ) heqM
      _ = _ := by rw [Measure.conv_add, Measure.conv_smul_right, Measure.conv_dirac_zero, hfd, hνeq]
  have hκcont := kernelContinuousOfRenewalDensityEquationV1 κ f d⁻¹ (inv_pos.mpr hd)
    hκm hfm hκi hfi hκzero hfzero hκpos hfpos hκanti hFcont hRule
  have hKcont : ContinuousOn K (Ioi (0 : ℝ)) := by
    refine ((continuousOn_const : ContinuousOn (fun _ : ℝ => d) (Ioi (0 : ℝ))).mul hκcont).congr ?_
    intro x hx
    change K x = d * κ x
    rw [hκeq x hx, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  exact (negativeTailContinuousIffAtomlessV1 j D.negativeJumps hfin).1 hKcont


