-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_1_bpr_emission_budgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:01:19.175693+00:00
-- url     : https://prove2.me/submissions/03608264-e212-4451-9767-fc697f7b4374

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_65.hex_66.Thm_CarbonPricingTraffic_theorem_3_4
import Theorems.hex_34.hex_5c.Thm_CarbonPricingTraffic_theorem_3_4_strict
import Theorems.hex_be.hex_0d.Thm_CarbonPricingTraffic_section_6_1_bpr_carbon_poa

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (A B C : E → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e) (hC : ∀ e, 0 < C e) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (Bud : ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let g : N.Flow → N.Flow := fun x ip =>
      ∑ e ∈ Finset.univ.filter (uses ip), A e * (1 + B e * (load x e / C e) ^ 4)
    N.StrictlyFeasible (fun (_ : Unit) => g) (fun _ => Bud) →
      N.BudgetImplementable τ (fun (_ : Unit) => g)
          (fun _ => 1 / (1 - 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) * Bud) ∧
        ∀ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ τ →
          N.StrictlyImplementable τ (fun (_ : Unit) => g)
            (fun _ => 1 / (1 - 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) * Bud) := by
  intro load g hBud
  have hs : IsSmooth N g 1 (4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) :=
    (section_6_1_bpr_carbon_poa N uses A B C (fun _ => 0) hA hB hC (fun _ => le_rfl) 0 le_rfl).1
  have hgc : ContinuousOn g N.feasible := by
    apply Continuous.continuousOn
    refine continuous_pi fun ip => ?_
    show Continuous fun x : N.Flow =>
      ∑ e ∈ Finset.univ.filter (uses ip), A e * (1 + B e * ((∑ k ∈ Finset.univ.filter
        (fun k => uses k e), x k) / C e) ^ 4)
    fun_prop
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · exact (theorem_3_4 N τ (fun _ => g) hτ (fun _ => hgc) (fun _ => 1)
      (fun _ => 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) (fun _ => hs)).1 (fun _ => Bud) hBud
  · have h := theorem_3_4_strict N τ Φ hΦ hτ (fun _ => g) (fun _ => hgc) (fun _ => 1)
      (fun _ => 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) (fun _ => hs) (fun _ => Bud) hBud
    simpa using h
