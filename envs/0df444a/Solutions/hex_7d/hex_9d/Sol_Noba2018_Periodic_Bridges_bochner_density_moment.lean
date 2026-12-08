-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.bochner_density_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:15:59.668792+00:00
-- url     : https://prove2.me/submissions/c19bb4d7-5894-4123-a965-662b3f7a90c4

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d f : Ω → ℝ) (hd : Measurable d) (hP : ∀ᵐ w ∂μ, 0 ≤ d w)
    (r : ℝ) (hr : 0 ≤ r) (hI : Integrable (fun w => d w*f w) μ) :
    let K := ENNReal.ofReal r • μ.withDensity (fun w => ENNReal.ofReal (d w))
    Integrable f K ∧ (∫ w, f w ∂K) = r*(∫ w, d w*f w ∂μ) := by
  let D (w : Ω) := ENNReal.ofReal (d w)
  let N := μ.withDensity D
  have hD : Measurable D := hd.ennreal_ofReal
  have hTop : ∀ᵐ w ∂μ, D w < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have he : (fun w => (D w).toReal • f w) =ᵐ[μ] (fun w => d w*f w) := by
    filter_upwards [hP] with w hw
    simp [D,ENNReal.toReal_ofReal hw,smul_eq_mul]
  have hInt : Integrable f N :=
    (integrable_withDensity_iff_integrable_smul' hD hTop).mpr (hI.congr he.symm)
  refine ⟨hInt.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  change (∫ w, f w ∂(ENNReal.ofReal r • N)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal hr, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hD hTop,integral_congr_ae he]
