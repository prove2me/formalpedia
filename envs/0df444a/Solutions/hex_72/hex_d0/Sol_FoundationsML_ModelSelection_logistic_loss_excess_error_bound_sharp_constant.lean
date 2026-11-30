-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_loss_excess_error_bound_sharp_constant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:30.177839+00:00
-- url     : https://prove2.me/submissions/ee371a31-1c79-4352-8096-f8145864884e

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_8c.hex_b9.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_v2
import Theorems.hex_b0.hex_f6.Thm_FoundationsML_ModelSelection_logistic_zhang_constant_sqrt_log_two_half_sharp

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt (2 * Real.log 2) * (ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) hΦstar) ^ (1 / 2 : ℝ) := by
  have hsp : ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (1 + Real.exp t)) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp t))
        (Real.exp t / (1 + Real.exp t)) t := fun t =>
      ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)
    refine Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt) ?_
    intro a b hab
    rw [(hd a).deriv, (hd b).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Real.exp_le_exp.2 hab
    nlinarith
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => Real.logb 2 (1 + Real.exp t)) := by
    have := hsp.smul (show (0:ℝ) ≤ (Real.log 2)⁻¹ by positivity)
    refine this.congr (fun t _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Real.logb]; ring
  have hmono : Monotone (fun t : ℝ => Real.logb 2 (1 + Real.exp t)) := fun a b hab =>
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by have := Real.exp_le_exp.2 hab; linarith)
  have key := convex_surrogate_bound_v2 DX η hη_meas hη (fun t => Real.logb 2 (1 + Real.exp t)) hconv hmono
    hΦstar hΦstar_meas hΦstar_min hΦstar_int 2 (Real.sqrt (Real.log 2 / 2)) (by norm_num)
    (Real.sqrt_pos.mpr (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity))
    (fun x => logistic_zhang_constant_sqrt_log_two_half_sharp.1 η x (hη x) (hΦstar x)
      (hΦstar_min x))
    h hh_meas hh_int
  have e : 2 * Real.sqrt (Real.log 2 / 2) = Real.sqrt (2 * Real.log 2) := by
    have h4 : 2 * Real.log 2 = 2 ^ 2 * (Real.log 2 / 2) := by ring
    rw [h4, Real.sqrt_mul' _ (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity),
      Real.sqrt_sq (by norm_num)]
  rw [e] at key
  simpa using key
