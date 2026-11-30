-- Prove2me | solution 1 for NullConeGravity.schwarzschild_clock_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:32:04.909155+00:00
-- url     : https://prove2.me/submissions/5136af73-55d7-4c71-bcae-57744f010715

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Positivity

open MeasureTheory

/-- The focused clock and area moments in Eq. (5.55) of Chandrasekaran v1,
for the normalized joint spectral law on the clock-admitted states. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (area clock : Ω → ℝ) (ε L : ℝ) (hε : ε < 1)
    (hArea : AEMeasurable area μ) (hClock : AEMeasurable clock μ)
    (areaNonnegative : ∀ᵐ x ∂μ, 0 ≤ area x)
    (clockSupport : ∀ᵐ x ∂μ, 0 ≤ clock x ∧ clock x ≤ L)
    (focusing : ∀ᵐ x ∂μ, (1 - ε) * Real.sqrt (area x / (4 * Real.pi)) ≤ clock x) :
    let r_h := Real.sqrt ((∫ x, area x ∂μ) / (4 * Real.pi))
    (∀ᵐ x ∂μ, area x ≤ (4 * Real.pi) * (L / (1 - ε)) ^ 2) ∧
    Integrable area μ ∧ Integrable clock μ ∧ Integrable (fun x => clock x ^ 2) μ ∧
    (1 - ε)^2 * r_h^2 ≤ (∫ x, clock x ^ 2 ∂μ) ∧
    (∫ x, clock x ^ 2 ∂μ) ≤ L * (∫ x, clock x ∂μ) := by
  intro r_h
  let c := 1 - ε
  let B : ℝ := 4 * Real.pi
  have hc : 0 < c := sub_pos.mpr hε
  have hB : 0 < B := by dsimp [B]; positivity
  have hClockSqBound : ∀ᵐ x ∂μ, clock x ^ 2 ≤ L ^ 2 := by
    filter_upwards [clockSupport] with x hx
    exact (sq_le_sq₀ hx.1 (hx.1.trans hx.2)).mpr hx.2
  have hPointwiseFloor : ∀ᵐ x ∂μ, c^2 * (area x / B) ≤ clock x ^ 2 := by
    filter_upwards [areaNonnegative, clockSupport, focusing] with x ha ht hf
    have h := (sq_le_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg (area x / B))) ht.1).mpr hf
    rwa [mul_pow, Real.sq_sqrt (div_nonneg ha hB.le)] at h
  have hAreaBound : ∀ᵐ x ∂μ, area x ≤ B * (L / c)^2 := by
    filter_upwards [hPointwiseFloor, hClockSqBound] with x hf ht
    have hd : area x / B ≤ L^2 / c^2 := by
      apply (le_div_iff₀ (pow_pos hc 2)).mpr
      simpa only [mul_comm (area x / B)] using hf.trans ht
    simpa only [div_pow, mul_comm B] using (div_le_iff₀ hB).mp hd
  have hAreaInt : Integrable area μ := by
    refine (integrable_const (B * (L / c)^2)).mono' hArea.aestronglyMeasurable ?_
    filter_upwards [areaNonnegative, hAreaBound] with x h0 hx
    simpa only [Real.norm_of_nonneg h0] using hx
  have hClockInt : Integrable clock μ := by
    refine (integrable_const L).mono' hClock.aestronglyMeasurable ?_
    filter_upwards [clockSupport] with x hx
    simpa only [Real.norm_of_nonneg hx.1] using hx.2
  have hClockSqInt : Integrable (fun x => clock x ^ 2) μ := by
    refine (integrable_const (L^2)).mono' (hClock.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hClockSqBound] with x hx
    simpa only [Real.norm_of_nonneg (sq_nonneg (clock x))] using hx
  have hrSq : r_h ^ 2 = (∫ x, area x ∂μ) / B :=
    Real.sq_sqrt (div_nonneg (integral_nonneg_of_ae areaNonnegative) hB.le)
  refine ⟨hAreaBound, hAreaInt, hClockInt, hClockSqInt, ?_, ?_⟩
  · change c^2 * r_h^2 ≤ _
    rw [hrSq, ← integral_div, ← integral_const_mul]
    exact integral_mono_ae ((hAreaInt.div_const B).const_mul (c^2)) hClockSqInt hPointwiseFloor
  · rw [← integral_const_mul]
    apply integral_mono_ae hClockSqInt (hClockInt.const_mul L)
    filter_upwards [clockSupport] with x hx
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hx.2 hx.1

#print axioms solution

