-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_multi_pollutant_pigouvian_tolls
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:24:26.428646+00:00
-- url     : https://prove2.me/submissions/3d29c041-6b3f-46bd-b789-7f9b7d797aea

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_55.hex_8e.Thm_CarbonPricingTraffic_section_1_2_pigouvian_carbon_tolls

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ)
    (σ : J → ℝ) (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j xs ≤
      ∑ ip, τ y ip * y ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j y) →
      xs ∈ N.WE (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) (Inst.constExt g0) σ := by
  intro load τ θ hopt
  let g1 : N.Path → ℝ := fun ip => ∑ j, σ j * g0 j ip
  have hG : ∀ y : N.Flow, ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j y = 1 * N.G1 g1 y := by
    intro y
    simp only [Inst.totalExt, Inst.constExt, Inst.G1, g1, one_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun j _ => by ring
  have hopt' : ∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + 1 * N.G1 g1 xs ≤
      ∑ ip, τ y ip * y ip + 1 * N.G1 g1 y := by
    intro y hy
    rw [← hG, ← hG]
    exact hopt y hy
  have hW := section_1_2_pigouvian_carbon_tolls N uses t t' ht g1 1 xs hxs hopt'
  refine ⟨hW.1, fun i p q hp => ?_⟩
  have h := hW.2 i p q hp
  have e : ∀ ip, Inst.pricedCost (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e)
      (Inst.constExt g0) σ xs ip = τ xs ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e + 1 * g1 ip := by
    intro ip
    simp only [Inst.pricedCost, Inst.constExt, g1, one_mul]
  rw [e, e]
  exact h
