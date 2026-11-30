-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_s3_interval_j_original_inclusive_stopped_prejump_cap_large_mark_L1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T00:12:39.594875+00:00
-- url     : https://prove2.me/submissions/cb070a80-fae4-423b-8e6b-e9b02f8a0738

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_94.hex_ee.Thm_AvramDividend_Classical_avram_wave3_04_postPaymentReserve_leftLim_stronglyPredictable
import Theorems.hex_69.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_inclusiveSurvival_stronglyPredictable
import Theorems.hex_b4.hex_0b.Thm_AvramDividend_Classical_avram_p4_c_generator_finite_clock_raw_large_mark_L1
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- The original physical stopped pre-jump reserve, on a genuinely capped
interior region, has integrable raw large-negative-mark generator increments. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (τ : Ω → ℝ≥0∞)
    (hτ : IsStoppingTime 𝓕.rightCont τ)
    (v ε : ℝ) (hv : 0 ≤ v) (hε : 0 < ε)
    (hStoppedReserveCap : ∀ p : ℝ≥0 × Ω,
      (p.1 : ℝ≥0∞) ≤ τ p.2 →
      Function.leftLim (fun s : ℝ≥0 =>
        x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc 0 v)
    (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    [IsFiniteMeasure μ] :
    (letI : MeasurableSpace (ℝ≥0 × Ω) :=
      𝓕.rightCont.predictable;
     let Y : ℝ≥0 × Ω → ℝ := fun p =>
      Function.leftLim (fun s : ℝ≥0 =>
        x + X.X s p.2 - rightLimit D s p.2) p.1;
     let R : ℝ≥0 × Ω → ℝ := fun p =>
      (if (p.1 : ℝ≥0∞) ≤ τ p.2 then (1 : ℝ) else 0) * Y p;
     Integrable
      (fun p : (ℝ≥0 × Ω) × ℝ => w (R p.1 + p.2) - w (R p.1))
      (μ.prod (X.ν.restrict (Iio (-ε))))) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) :=
    𝓕.rightCont.predictable
  let Y : ℝ≥0 × Ω → ℝ := fun p =>
    Function.leftLim (fun s : ℝ≥0 =>
      x + X.X s p.2 - rightLimit D s p.2) p.1
  have hY : Measurable Y :=
    (avram_wave3_04_postPaymentReserve_leftLim_stronglyPredictable
      X x D hD).measurable
  have hStop : Measurable (fun p : ℝ≥0 × Ω =>
      if (p.1 : ℝ≥0∞) ≤ τ p.2 then (1 : ℝ) else 0) :=
    (avram_wave3_04_inclusiveSurvival_stronglyPredictable
      τ hτ).measurable
  let R : ℝ≥0 × Ω → ℝ := fun p =>
    (if (p.1 : ℝ≥0∞) ≤ τ p.2 then (1 : ℝ) else 0) * Y p
  have hR : Measurable R := hStop.mul hY
  have hRcap : ∀ p, R p ∈ Icc 0 v := by
    intro p
    by_cases hp : (p.1 : ℝ≥0∞) ≤ τ p.2
    · simpa only [R, if_pos hp, one_mul, Y] using
        (hStoppedReserveCap p hp)
    · have h0 : (0 : ℝ) ∈ Icc 0 v := ⟨le_rfl, hv⟩
      simpa only [R, if_neg hp, zero_mul] using h0
  simpa only [R, Y] using
    (avram_p4_c_generator_finite_clock_raw_large_mark_L1
      X μ R hR w v ε hv hε hw_cont hw_neg hRcap)
