-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_carbon_price_as_congestion_toll
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:00:32.303939+00:00
-- url     : https://prove2.me/submissions/066f101d-6b4e-40b6-80ad-6d7e478dd4d0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ce.hex_89.Thm_CarbonPricingTraffic_section_1_2_marginal_cost_tolls

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (ge : E → ℝ) (σ : ℝ) (xs : N.Flow)
    (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ e, θ e = σ * ge e) →
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      xs ∈ N.WE1 τ (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e) σ := by
  intro load τ θ hprop hopt
  obtain ⟨hW, -⟩ := section_1_2_marginal_cost_tolls N uses t t' ht xs hxs hopt
  refine ⟨hW.1, fun i p q hp => ?_⟩
  have hc := hW.2 i p q hp
  have e : ∀ ip, Inst.pricedCost τ (N.single (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e))
      (fun _ => σ) xs ip = τ xs ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e := by
    intro ip
    simp only [Inst.pricedCost, Inst.single, Fintype.sum_unique, hprop, Finset.mul_sum]
  rw [e, e]
  exact hc
