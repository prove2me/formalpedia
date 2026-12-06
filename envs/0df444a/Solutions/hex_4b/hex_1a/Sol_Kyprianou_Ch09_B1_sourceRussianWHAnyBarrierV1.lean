-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianWHAnyBarrierV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:55:12.865483+00:00
-- url     : https://prove2.me/submissions/af5e4a78-f512-4ecb-a914-dcea7812015b

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_a8.hex_ce.Thm_Kyprianou_Ch09_B1_sourceRussianWHClockCalculusV1
import Theorems.hex_31.hex_d8.Thm_Kyprianou_Ch09_B1_sourceRussianWeightedResolventAnyBarrierV1
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open Kyprianou.Ch09.B1

/-- Closed form of the direct original-measure Russian tail resolvent
from the exact exponential supremum law and independent drawdown CDF. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S D : Ω → ℝ) (x z q φ : ℝ) (W : ℝ → ℝ)
    (hS : AEMeasurable S P) (hD : AEMeasurable D P) (hInd : IndepFun S D P)
    (hx : 0 ≤ x) (hφ : 1 < φ) (hSLaw : P.map S = expMeasure φ)
    (hν0 : (P.map D) (Iio 0) = 0)
    (hWneg : ∀ y < 0, W y = 0) (hWcont : ContinuousOn W (Ici 0))
    (hZcont : Continuous (scaleZ q W))
    (hCDF : ∀ y ≥ 0, cdf (P.map D) y = q / φ * W y -
      q * ∫ s in (0 : ℝ)..y, W s) :
    (∫ ω, if z < D ω + (max x (S ω) - S ω) then Real.exp (max x (S ω)) else 0 ∂P) =
      Real.exp x * scaleZ q W (z-x) +
        Real.exp ((1-φ)*x) * ((scaleZ q W z - q*W z)/(φ-1)) := by
  let ν := P.map D
  let G : ℝ → ℝ := fun y => ν.real (Ioi y)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hD
  have hφ0 : 0 < φ := zero_lt_one.trans hφ
  have hGexact := sourceRussianWHClockCalculusV1.2.1 ν q φ W hν0 hWneg hCDF
  have hGM : Measurable G :=
    (show Antitone G from fun u v huv => measureReal_mono (Ioi_subset_Ioi_iff.mpr huv)).measurable
  have hGbounds (y : ℝ) : 0 ≤ G y ∧ G y ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, by
      simp only [G, ← probReal_univ (μ := ν)]
      exact measureReal_mono (subset_univ _)⟩
  let J : ℝ → ℝ := fun s => φ * Real.exp (-φ * s)
  let K : ℝ → ℝ := fun s => J s * G (z-x+s)
  have hJc : Continuous J := by dsimp [J]; fun_prop
  have hK : IntervalIntegrable K volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have hJ : IntegrableOn J (Icc 0 x) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).1 (hJc.intervalIntegrable 0 x)
    refine hJ.mono' ((hJc.measurable.mul (hGM.comp (measurable_id.const_add (z-x)))).aestronglyMeasurable) ?_
    filter_upwards with s
    have hJ0 : 0 ≤ J s := mul_nonneg hφ0.le (Real.exp_nonneg _)
    change ‖J s * G (z-x+s)‖ ≤ J s
    rw [Real.norm_of_nonneg (mul_nonneg hJ0 (hGbounds _).1)]
    exact mul_le_of_le_one_right hJ0 (hGbounds _).2
  have hI0 : IntervalIntegrable (fun s : ℝ => φ * Real.exp (-φ * s) * (1 : ℝ)) volume 0 0 :=
    by simp [IntervalIntegrable]
  have hExpBound : Integrable (fun s : ℝ => Real.exp (max 0 s)) (expMeasure φ) := by
    apply Integrable.of_integral_ne_zero
    have hE := sourceRussianWHClockCalculusV1.2.2 φ 0 0 (fun _ => 1) hφ le_rfl hI0
    rw [show (∫ s, Real.exp (max 0 s) ∂expMeasure φ) = φ / (φ-1) by simpa using hE]
    exact div_ne_zero hφ0.ne' (sub_ne_zero.mpr hφ.ne')
  have hExp : Integrable Real.exp (expMeasure φ) := by
    apply hExpBound.mono' Real.continuous_exp.aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (le_max_right _ _)
  rw [sourceRussianWHClockCalculusV1.1 P S D x z φ hS hD hInd hφ0 hSLaw hExp]
  change (∫ s, Real.exp (max x s) * G (z - max x s + s) ∂expMeasure φ) = _
  rw [sourceRussianWHClockCalculusV1.2.2 φ x z G hφ hx hK]
  rw [sourceRussianWeightedResolventAnyBarrierV1 q φ x z W hφ hx hWneg hWcont hZcont G hGexact hK]
  rw [mul_add, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring
