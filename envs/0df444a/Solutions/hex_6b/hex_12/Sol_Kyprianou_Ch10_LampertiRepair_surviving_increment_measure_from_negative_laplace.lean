-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.surviving_increment_measure_from_negative_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:25:31.196826+00:00
-- url     : https://prove2.me/submissions/75ba7879-0058-4ff2-af82-c52561f2358a

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_e2.hex_90.Thm_Kyprianou_Ch10_LampertiRepair_negative_laplace_determines_real_measure
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A R : Set Ω) (D : Ω → ℝ) (hD : Measurable D)
    (μ : Measure ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hμ : ∀ q > (0:ℝ), Integrable (fun x : ℝ => Real.exp (-q*x)) μ)
    (hMom : ∀ q > (0:ℝ),
      (∫⁻ w in A ∩ R, ENNReal.ofReal (Real.exp (-q * D w)) ∂P) =
        c * ∫⁻ x, ENNReal.ofReal (Real.exp (-q*x)) ∂μ) :
    Measure.map D (P.restrict (A ∩ R)) = c • μ := by
  let ν := Measure.map D (P.restrict (A ∩ R))
  have hm (q : ℝ) : Measurable (fun x : ℝ => Real.exp (-q*x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have he (q : ℝ) (hq : 0 < q) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (-q*x)) ∂ν) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-q*x)) ∂(c • μ) := by
    calc
      _ = ∫⁻ w in A ∩ R, ENNReal.ofReal (Real.exp (-q * D w)) ∂P := by
        simpa [ν,Function.comp_def] using
          (lintegral_map (μ := P.restrict (A ∩ R)) (ENNReal.measurable_ofReal.comp (hm q)) hD)
      _ = _ := by rw [hMom q hq, lintegral_smul_measure]; rfl
  have hν' (q : ℝ) (hq : 0 < q) : Integrable (fun x : ℝ => Real.exp (-q*x)) (c • μ) :=
    (hμ q hq).smul_measure hc
  have hν (q : ℝ) (hq : 0 < q) : Integrable (fun x : ℝ => Real.exp (-q*x)) ν := by
    refine ⟨(hm q).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
      he q hq]
    exact (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)).mp (hν' q hq).2
  refine Kyprianou.Ch10.LampertiRepair.negative_laplace_determines_real_measure ν (c • μ) hν hν' ?_
  intro q hq
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
      (hm q).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
      (hm q).aestronglyMeasurable, he q hq]
