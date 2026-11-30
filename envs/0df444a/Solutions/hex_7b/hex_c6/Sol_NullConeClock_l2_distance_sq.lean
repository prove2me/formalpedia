-- Prove2me | solution 1 for NullConeClock.l2_distance_sq
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:14:47.783075+00:00
-- url     : https://prove2.me/submissions/d082cb95-cba1-46c4-bb13-0395a00eb25b

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ClockBoostProof2
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integral_sq_enorm (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def]
  simpa [ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := ⇑f) (p := 2) (by norm_num)).symm

theorem integral_norm_sq_real (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).aestronglyMeasurable)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    integral_sq_enorm, ENNReal.toReal_pow, toReal_enorm]

end
end ClockBoostProof2

open ClockBoostProof2

theorem solution {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℂ 2 μ) :
    ‖f - g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [← integral_norm_sq_real]
  exact integral_congr_ae ((Lp.coeFn_sub f g).mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
