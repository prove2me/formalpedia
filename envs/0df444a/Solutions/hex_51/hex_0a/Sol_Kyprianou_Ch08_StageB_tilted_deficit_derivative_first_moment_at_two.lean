-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.tilted_deficit_derivative_first_moment_at_two
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:03:35.658015+00:00
-- url     : https://prove2.me/submissions/21c3ab24-8910-4b79-a32e-c7debd277329

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- If the exponential deficit integral at tilt two agrees locally with a
linear drift minus an exponent, its derivative is the tilted first moment. -/
theorem solution (ν : Measure ℝ) (d m : ℝ) (ψ : ℝ → ℝ)
    (hd : HasDerivAt ψ m 2)
    (hBase : IntegrableOn (fun z : ℝ => 1 - Real.exp (2 * z)) (Iio 0) ν)
    (hBound : IntegrableOn (fun z : ℝ => (-z) * Real.exp z) (Iio 0) ν)
    (hRep : ∀ a : ℝ, 1 < a → d * a - ψ a = ∫ z in Iio (0 : ℝ), (1 - Real.exp (a * z)) ∂ν) :
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (2 * z)) * ENNReal.ofReal (-z) ∂ν) =
      ENNReal.ofReal (d - m) := by
  let μ := ν.restrict (Iio (0 : ℝ))
  let G (a z : ℝ) := 1 - Real.exp (a * z)
  let J (a z : ℝ) := (-z) * Real.exp (a * z)
  have hNeg : ∀ᵐ z ∂μ, z < 0 := self_mem_ae_restrict measurableSet_Iio
  have hFm (a : ℝ) : Measurable (G a) := by dsimp [G]; fun_prop
  have hJm (a : ℝ) : Measurable (J a) := by dsimp [J]; fun_prop
  have hDer (a z : ℝ) : HasDerivAt (fun t => G t z) (J a z) a := by
    have hh := (hasDerivAt_const a (1 : ℝ)).sub (((hasDerivAt_id a).mul_const z).exp)
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun t => Real.exp (t * z))
      ((-z) * Real.exp (a * z)) a
    rw [neg_mul, mul_comm z (Real.exp (a * z))]
    simpa only [id, one_mul, zero_sub, Function.comp_def] using hh
  obtain ⟨hInt, hGrad⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Ioi 1) (x₀ := (2 : ℝ)) (F := G) (F' := J)
    (bound := fun z => (-z) * Real.exp z) (Ioi_mem_nhds (by norm_num))
    (Filter.Eventually.of_forall fun a => (hFm a).aestronglyMeasurable)
    hBase (hJm 2).aestronglyMeasurable
    (by
      filter_upwards [hNeg] with z hz
      intro a ha
      have ha' : 1 < a := ha
      have he : a * z ≤ z := by nlinarith
      change ‖(-z) * Real.exp (a * z)‖ ≤ (-z) * Real.exp z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (neg_nonneg.mpr hz.le) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (neg_nonneg.mpr hz.le))
    hBound (Filter.Eventually.of_forall fun z a _ => hDer a z)
  have hDiff : HasDerivAt ((fun a : ℝ => d * a) - ψ) (d - m) 2 := by
    simpa only [mul_one, id] using ((hasDerivAt_id (2 : ℝ)).const_mul d).sub hd
  have hDiff' : HasDerivAt (fun a : ℝ => ∫ z, G a z ∂μ) (d - m) 2 :=
    hDiff.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))
        fun a ha => (hRep a ha).symm)
  have hs : (∫ z, J 2 z ∂μ) = d - m := hGrad.unique hDiff'
  rw [← hs, ofReal_integral_eq_lintegral_ofReal hInt]
  · apply lintegral_congr_ae
    filter_upwards [hNeg] with z hz
    change ENNReal.ofReal (Real.exp (2 * z)) * ENNReal.ofReal (-z) =
      ENNReal.ofReal ((-z) * Real.exp (2 * z))
    rw [ENNReal.ofReal_mul (neg_nonneg.mpr hz.le), mul_comm]
  · filter_upwards [hNeg] with z hz
    exact mul_nonneg (neg_nonneg.mpr hz.le) (Real.exp_pos _).le
