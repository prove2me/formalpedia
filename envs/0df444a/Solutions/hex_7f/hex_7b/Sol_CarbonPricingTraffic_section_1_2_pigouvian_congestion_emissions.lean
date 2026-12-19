-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_pigouvian_congestion_emissions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:15:23.922479+00:00
-- url     : https://prove2.me/submissions/fd4137f2-08bb-4559-9b6b-c1efaa20fc70

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ce.hex_89.Thm_CarbonPricingTraffic_section_1_2_marginal_cost_tolls

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' q q' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (hq : ∀ e z, HasDerivAt (q e) (q' e z) z) (σ : ℝ)
    (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), q e (load x e)
    let θ : E → ℝ := fun e => load xs e * (t' e (load xs e) + σ * q' e (load xs e))
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + σ * ∑ ip, g xs ip * xs ip ≤
      ∑ ip, τ y ip * y ip + σ * ∑ ip, g y ip * y ip) →
      xs ∈ N.WE (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e)
        (fun (_ : Unit) => g) (fun _ => σ) := by
  intro load τ g θ hopt
  let h : E → ℝ → ℝ := fun e z => t e z + σ * q e z
  let h' : E → ℝ → ℝ := fun e z => t' e z + σ * q' e z
  have hh : ∀ e z, HasDerivAt (h e) (h' e z) z := fun e z => (ht e z).add ((hq e z).const_mul σ)
  have hsplit : ∀ x ip, (∑ e ∈ Finset.univ.filter (uses ip), h e (load x e)) = τ x ip + σ * g x ip := by
    intro x ip
    simp only [h, τ, g, Finset.sum_add_distrib, Finset.mul_sum]
  have hTT : ∀ y : N.Flow, ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), h e (load y e)) * y ip =
      ∑ ip, τ y ip * y ip + σ * ∑ ip, g y ip * y ip := by
    intro y
    simp only [hsplit, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hopt' : ∀ y ∈ N.feasible,
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), h e (load xs e)) * xs ip ≤
        ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), h e (load y e)) * y ip := by
    intro y hy
    rw [hTT, hTT]
    exact hopt y hy
  obtain ⟨hW, -⟩ := section_1_2_marginal_cost_tolls N uses h h' hh xs hxs hopt'
  refine ⟨hW.1, fun i p q hp => ?_⟩
  have hc := hW.2 i p q hp
  have e : ∀ ip, Inst.pricedCost (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e)
      (fun (_ : Unit) => g) (fun _ => σ) xs ip =
      (∑ e ∈ Finset.univ.filter (uses ip), h e (load xs e)) +
        ∑ e ∈ Finset.univ.filter (uses ip), load xs e * h' e (load xs e) := by
    intro ip
    rw [hsplit]
    simp only [Inst.pricedCost, Fintype.sum_unique, θ, h']
    ring
  rw [e, e]
  exact hc
