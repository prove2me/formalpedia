-- Prove2me | solution 1 for signedBoundedVariationCanonicalDriftGivesAllSameSignHitsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:47:49.006613+00:00
-- url     : https://prove2.me/submissions/2a3ee84b-44b6-4a21-9fec-8b8b7ed8dfa9

import Mathlib
import Theorems.hex_de.hex_83.Thm_positiveCanonicalDriftImpliesCreepingAtEveryPositiveLevelV1
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open Set Filter MeasureTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (σ : NNReal) (Pi : Measure ℝ)
    (hT : IsLevyKhintchineTriplet P X b σ Pi)
    (hBV : σ = 0 ∧ (∫⁻ y in {y : ℝ | |y| < 1}, ENNReal.ofReal |y| ∂Pi) < ⊤) :
    let d := b - ∫ y in {y : ℝ | |y| < 1}, y ∂Pi
    (0 < d → ∀ x : ℝ, 0 < x → 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}) ∧
    (d < 0 → ∀ x : ℝ, x < 0 → 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}) := by
  have positiveCreepAtPositiveLevelImpliesExactPointHitV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hzero : ∀ᵐ w ∂P, X 0 w = 0)
      (x : ℝ) (hx : 0 < x)
      (hc : 0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x) :
      0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
    let T (w : Ω) := passageFiniteTime X (fun _ => ⊤) x w
    let A := {w | PassageFinite X (fun _ => ⊤) x w ∧ passageOvershoot X (fun _ => ⊤) x w = 0}
    let B := {w | ∃ t : NNReal, 0 < t ∧ X t w = x}
    have hA : 0 < P A := ENNReal.toReal_pos_iff.mp hc |>.1
    have hab : ∀ᵐ w ∂P, w ∈ A → w ∈ B := by
      filter_upwards [hzero] with w hw hA'
      have ht : X (T w) w = x := sub_eq_zero.mp hA'.2
      have ht' : 0 < T w := by
        apply pos_iff_ne_zero.mpr
        intro h0
        rw [h0,hw] at ht
        exact hx.ne' ht.symm
      exact ⟨T w,ht',ht⟩
    exact hA.trans_le (measure_mono_ae hab)


  let d := b - ∫ y in {y : ℝ | |y| < 1}, y ∂Pi
  change (0 < d → _) ∧ (d < 0 → _)
  constructor
  · intro hd x hx
    exact positiveCreepAtPositiveLevelImpliesExactPointHitV1 P X hX.2.1 x hx
      (positiveCanonicalDriftImpliesCreepingAtEveryPositiveLevelV1 P X hX b σ Pi hT hBV hd x hx)
  · intro hd x hx
    let Y (t : NNReal) (w : Ω) := -X t w
    let ν := Pi.map (fun y : ℝ => -y)
    let K := {y : ℝ | |y| < 1}
    have hK : MeasurableSet K := measurableSet_lt continuous_abs.measurable measurable_const
    have hY := Kyprianou.Ch06.Bridges.negRealLevyProcessV2 P X hX
    have hTY := (realLevyTripletReflectedV1 P X b σ Pi hT).1
    have hν (f : ℝ → ℝ≥0∞) (hf : Measurable f)
        (he : ∀ y, f (-y) = f y) : (∫⁻ y in K, f y ∂ν) = ∫⁻ y in K, f y ∂Pi := by
      rw [← lintegral_indicator hK,← lintegral_indicator hK]
      change (∫⁻ y, K.indicator f y ∂Pi.map Neg.neg) = _
      rw [lintegral_map (hf.indicator hK) measurable_neg]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ K
      · have hy' : -y ∈ K := by simpa [K,abs_neg] using hy
        rw [indicator_of_mem hy,indicator_of_mem hy',he]
      · have hy' : -y ∉ K := by simpa [K,abs_neg] using hy
        rw [indicator_of_notMem hy,indicator_of_notMem hy']
    have hBY : σ = 0 ∧ (∫⁻ y in K, ENNReal.ofReal |y| ∂ν) < ⊤ := by
      refine ⟨hBV.1,?_⟩
      rw [hν _ (by fun_prop) (fun y => by simp)]
      exact hBV.2
    have hdY : -b - ∫ y in K, y ∂ν = -d := by
      rw [← integral_indicator hK]
      change -b - (∫ y, K.indicator id y ∂Pi.map (fun z : ℝ => -z)) = -d
      rw [integral_map
        (show Measurable (fun z : ℝ => -z) from measurable_neg).aemeasurable
        ((measurable_id.indicator hK : Measurable (K.indicator id)).aestronglyMeasurable)]
      have he : (fun y : ℝ => K.indicator id (-y)) = fun y => -(K.indicator id y) := by
        funext y
        by_cases hy : y ∈ K
        · have hy' : -y ∈ K := by simpa [K,abs_neg] using hy
          rw [indicator_of_mem hy,indicator_of_mem hy']
          rfl
        · have hy' : -y ∉ K := by simpa [K,abs_neg] using hy
          rw [indicator_of_notMem hy,indicator_of_notMem hy',neg_zero]
      rw [he,integral_neg,integral_indicator hK]
      dsimp [d,K]
      ring
    have hc := positiveCanonicalDriftImpliesCreepingAtEveryPositiveLevelV1
      P Y hY (-b) σ ν hTY hBY (hdY.symm ▸ neg_pos.mpr hd) (-x) (neg_pos.mpr hx)
    have hhit := positiveCreepAtPositiveLevelImpliesExactPointHitV1 P Y hY.2.1 (-x) (neg_pos.mpr hx) hc
    simpa only [Y,neg_inj] using hhit
