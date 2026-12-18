-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_implementability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:14:00.212483+00:00
-- url     : https://prove2.me/submissions/ff007ba1-cb14-4fc8-88b9-f3e03c05023c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_65.hex_66.Thm_CarbonPricingTraffic_theorem_3_4
import Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) (B : ℝ)
    (hB : N.StrictlyFeasible (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B)) :
    N.BudgetImplementable τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B / (1 - betaFn d)) := by
  have hsm := corollary_4_3_polynomial_smooth N δ hδ K d hd hK a ha
  have hcont : ContinuousOn (fun x : N.Flow => fun k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) N.feasible := by
    refine Continuous.continuousOn (continuous_pi fun k => ?_)
    refine continuous_finset_sum _ fun κ hκ => continuous_finset_sum _ fun e _ => ?_
    refine continuous_const.mul (continuous_const.mul ?_)
    exact (Real.continuous_rpow_const (hK κ hκ).1).comp
      (continuous_finset_sum _ fun l _ => continuous_const.mul (continuous_apply l))
  have h := (theorem_3_4 N τ _ hτ (fun _ => hcont) (fun _ => 1) (fun _ => betaFn d)
    (fun _ => hsm)).1 (fun _ => B) hB
  have heq : (fun (_ : Unit) => (1 : ℝ) / (1 - betaFn d) * B) = fun _ => B / (1 - betaFn d) := by
    funext _; ring
  simpa only [heq] using h
