-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_credit_scheme_system_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:56:15.748913+00:00
-- url     : https://prove2.me/submissions/4b496a83-a37c-4409-ab93-4de51a7bc538

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_ce.hex_89.Thm_CarbonPricingTraffic_section_1_2_marginal_cost_tolls

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    let κ : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), θ e
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      N.IsMarketEquilibrium τ κ (N.G1 κ xs) xs 1 ∧
      ((∀ e z, 0 ≤ z → 0 ≤ t' e z) → (∀ ip, 0 ≤ κ ip) ∧ 0 ≤ N.G1 κ xs) := by
  intro load τ θ κ hopt
  obtain ⟨hW, hθ⟩ := section_1_2_marginal_cost_tolls N uses t t' ht xs hxs hopt
  refine ⟨⟨zero_le_one, ⟨hW.1, fun i p q hp => ?_⟩, le_rfl, by ring⟩, fun hmon => ?_⟩
  · have h := hW.2 i p q hp
    simpa [Inst.pricedCost, Inst.single] using h
  · have hκ : ∀ ip, 0 ≤ κ ip := fun ip => Finset.sum_nonneg fun e _ => hθ hmon e
    exact ⟨hκ, Finset.sum_nonneg fun ip _ => mul_nonneg (hκ ip) (hxs.1 ip)⟩
