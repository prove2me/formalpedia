-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_market_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:34:24.286969+00:00
-- url     : https://prove2.me/submissions/2f4740d0-452f-4683-a04a-21422b4efdcc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_5c.hex_b9.Thm_CarbonPricingTraffic_theorem_3_4_market_equilibrium
import Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) (B : ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B) y) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤ B / (1 - betaFn d) ∧
      t * (Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x - B / (1 - betaFn d)) = 0 := by
  have hsm := corollary_4_3_polynomial_smooth N δ hδ K d hd hK a ha
  have hcont : ContinuousOn (fun x : N.Flow => fun k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) N.feasible := by
    refine Continuous.continuousOn (continuous_pi fun k => ?_)
    refine continuous_finsetSum _ fun κ hκ => continuous_finsetSum _ fun e _ => ?_
    refine continuous_const.mul (continuous_const.mul ?_)
    exact (Real.continuous_rpow_const (hK κ hκ).1).comp
      (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l))
  obtain ⟨p, hp, x, hx, hr, hs⟩ := theorem_3_4_market_equilibrium N τ hτ _ (fun _ => hcont)
    (fun _ => 1) (fun _ => betaFn d) (fun _ => hsm) (fun _ => B) hB
  have heq : (1 : ℝ) / (1 - betaFn d) * B = B / (1 - betaFn d) := by ring
  have hpx : (fun _ : Unit => p ()) = p := funext fun u => rfl
  refine ⟨p (), hp (), x, ?_, ?_, ?_⟩
  · rw [hpx]; exact hx
  · have := hr (); simp only [heq] at this; exact this
  · have := hs (); simp only [heq] at this; exact this
