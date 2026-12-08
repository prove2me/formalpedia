-- Prove2me | solution 1 for Noba2018.Periodic.forwardWaitDiscountIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:12:25.144267+00:00
-- url     : https://prove2.me/submissions/6db86f25-6158-4b2d-89c8-e8a8c68825cd

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → Ω → ℝ) (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hLaw : ∀ t ≥ 0, HasLaw (fun ω => F t ω-t) (expMeasure r) P)
    (hMoment : (∫⁻ y, ENNReal.ofReal (Real.exp (-q*y)) ∂expMeasure r) =
      ENNReal.ofReal (r/(q+r))) :
    (∫⁻ t : ℝ, ∫⁻ ω, if 0 ≤ t then ENNReal.ofReal (Real.exp (-q*F t ω)) else 0 ∂P) =
      ENNReal.ofReal (r/(q+r)/q) := by
  let p := r/(q+r)
  let A : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-q*y))
  have hmA : Measurable A :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  have hp : 0 ≤ p := div_nonneg hr.le (add_pos hq hr).le
  have he (t : ℝ) (ht : 0 ≤ t) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-q*F t ω)) ∂P) =
      ENNReal.ofReal p*A t := by
    calc
      _ = ∫⁻ ω, A t*A (F t ω-t) ∂P := by
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only [A]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      _ = ∫⁻ y, A t*A y ∂expMeasure r := (hLaw t ht).lintegral_comp
        ((measurable_const.mul hmA).aemeasurable)
      _ = _ := by
        rw [lintegral_const_mul _ hmA,hMoment,mul_comm]
  have hFi : IntegrableOn (fun y : ℝ => Real.exp (-q*y)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (exp_neg_integrableOn_Ioi 0 hq)
  have hLI : (∫⁻ t in Ici (0:ℝ), A t) = ENNReal.ofReal (1/q) := by
    unfold A
    rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le),
      integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr hq)]
    simp
  have houter : (fun t : ℝ => ∫⁻ ω,
      if 0 ≤ t then ENNReal.ofReal (Real.exp (-q*F t ω)) else 0 ∂P) =
      (Ici (0:ℝ)).indicator (fun t => ENNReal.ofReal p*A t) := by
    funext t
    by_cases h : 0 ≤ t
    · simpa only [h, if_true, indicator_of_mem (show t ∈ Ici (0:ℝ) from h)] using he t h
    · simp [h]
  rw [houter,lintegral_indicator measurableSet_Ici,lintegral_const_mul _ hmA,hLI,
    ← ENNReal.ofReal_mul hp]
  congr 1
  dsimp [p]
  ring

#print axioms solution
