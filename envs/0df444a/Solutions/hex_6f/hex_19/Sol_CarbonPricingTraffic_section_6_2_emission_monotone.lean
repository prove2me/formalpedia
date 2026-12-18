-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_emission_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:07:36.623729+00:00
-- url     : https://prove2.me/submissions/ebadd295-218a-47d4-b7bb-479140ca9539

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E] (uses : N.Path → E → Prop)
    [∀ ip e, Decidable (uses ip e)] (ge : E → ℝ) (hge : ∀ e, 0 ≤ ge e)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e) t₁)
    (hx₂ : x₂ ∈ N.WE1 τ (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e) t₂) :
    ∑ e, ge e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x₂ ip ≤
      ∑ e, ge e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x₁ ip := by
  have h := (CarbonPricingTraffic.lemma_4_1 N τ Φ hΦ
    (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e)
    (fun ip => Finset.sum_nonneg fun e _ => hge e) t₁ t₂ ht₁ ht x₁ x₂ hx₁ hx₂).1
  have key : ∀ x : N.Flow, N.G1 (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e) x =
      ∑ e, ge e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip := by
    intro x
    simp only [Inst.G1, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  rw [key, key] at h
  exact h
