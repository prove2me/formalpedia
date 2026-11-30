-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.setIntegral_eval_sq_Icc_clamped
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:18:56.124427+00:00
-- url     : https://prove2.me/submissions/4ea7d45d-a76a-4cc2-8b6c-e91841b724b8

import Definitions.hex_32.hex_63.Def_LevyStochCalc_Poisson_CompensatedMartingaleIncrement_F000
import Theorems.hex_fc.hex_65.Thm_LevyStochCalc_Poisson_Compensated_compensated_condExp_future_eq_zero
import Theorems.hex_e0.hex_9f.Thm_LevyStochCalc_Poisson_Compensated_martingale_simpleIntegral_compensated
import Theorems.hex_05.hex_70.Thm_LevyStochCalc_Poisson_Compensated_simpleIntegral_term_condExp_compensated

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Clamped compensator and increment boxes of the compensated simple integral

The compensator `∫₀ᵗ ∫_E |φ(s,e)|² ν(de) ds` of the quadratic variation in its explicit
clamped form `∑_i ν̂(timeRect i t) · ξᵢ²`, the a.e. decomposition of the increment
`simpleIntegral t − simpleIntegral s` over the increment rectangles
`timeRect i t \ timeRect i s` (each a clean box `Ioc a b ×ˢ Aᵢ`), and the box-level moment
identities behind the set-level isometry: independence of a future box increment from the
past, the weighted diagonal second moment, the vanishing of the weighted off-diagonal cross
terms, and cross-integrability of two compensated masses.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

/-! ### Clamped compensator

The compensator of the quadratic variation, `∫₀ᵗ ∫_E |φ(s,e)|² ν(de) ds`, in its
explicit clamped form `∑_i (referenceIntensity ν (timeRect i t)) · ξᵢ²`. -/


theorem _root_.solution
    {ν : Measure E} [SigmaFinite ν] {T : ℝ}
    (φ : SimplePredictable Ω E ν T) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume
      = ∑ i : Fin φ.N,
        (LevyStochCalc.Poisson.referenceIntensity ν (φ.timeRect i t)).toReal
          * (φ.ξ i ω) ^ 2 := by
  have h_norm_sq : ∀ x : ℝ, (‖x‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [show (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ from (ofReal_norm x).symm,
      ← ENNReal.ofReal_pow (norm_nonneg _), show ‖x‖ ^ 2 = x ^ 2 from by
        rw [Real.norm_eq_abs, sq_abs]]
  -- Inner mark-integral as a `toReal` of the inner lintegral.
  have hg_eq : ∀ s : ℝ, ∫ e, (φ.eval s e ω) ^ 2 ∂ν
      = (∫⁻ e, (‖φ.eval s e ω‖₊ : ℝ≥0∞) ^ 2 ∂ν).toReal := by
    intro s
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun e => sq_nonneg _))
      ((eval_mark_measurable φ s ω).pow_const 2).aestronglyMeasurable]
    congr 1
    exact lintegral_congr (fun e => (h_norm_sq _).symm)
  -- Outer time-integral as a `toReal` of the outer lintegral.
  rw [show (fun s : ℝ => ∫ e, (φ.eval s e ω) ^ 2 ∂ν)
        = (fun s : ℝ => (∫⁻ e, (‖φ.eval s e ω‖₊ : ℝ≥0∞) ^ 2 ∂ν).toReal) from funext hg_eq]
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun s => ENNReal.toReal_nonneg))
    (measurable_inner_lintegral_eval_sq φ ω).ennreal_toReal.aestronglyMeasurable.restrict]
  rw [show (fun s : ℝ => ENNReal.ofReal (∫⁻ e, (‖φ.eval s e ω‖₊ : ℝ≥0∞) ^ 2 ∂ν).toReal)
        = (fun s : ℝ => ∫⁻ e, (‖φ.eval s e ω‖₊ : ℝ≥0∞) ^ 2 ∂ν) from funext (fun s =>
      ENNReal.ofReal_toReal (inner_lintegral_eval_sq_ne_top φ s ω))]
  rw [lintegral_eval_sq_clamped φ ω ht]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (by simp)
    (referenceIntensity_timeRect_ne_top φ i t))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ENNReal.toReal_mul, mul_comm]
  congr 1
  rw [h_norm_sq, ENNReal.toReal_ofReal (sq_nonneg _)]
/-! ### Increment decomposition

The increment `simpleIntegral t − simpleIntegral s` decomposes (a.e.) over the
increment rectangles `timeRect i t \ timeRect i s`, the basis for the set-level
quadratic-variation isometry. -/

/-! ### Set-level quadratic-variation isometry

The increment squares onto the increment boxes; off-diagonal cross terms vanish
(independence + zero mean), and diagonal terms give the box intensities
(independence + `compensated_second_moment`). -/

end LevyStochCalc.Poisson.Compensated
