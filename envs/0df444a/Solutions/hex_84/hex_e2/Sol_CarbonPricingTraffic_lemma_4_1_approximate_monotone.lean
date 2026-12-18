-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_approximate_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:25:18.162372+00:00
-- url     : https://prove2.me/submissions/843f5a72-838a-47a6-bf77-123ac1e1e01b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_7c.hex_7e.Thm_CarbonPricingTraffic_lemma_4_1_potential_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (d : ℝ) (hd : 0 ≤ d)
    (hsand : ∀ x ∈ N.feasible, Ψ x ≤ Inst.totalExt (fun (_ : Unit) => g) () x ∧
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * Ψ x)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₁))
    (hx₂ : x₂ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₂)) :
    Inst.totalExt (fun (_ : Unit) => g) () x₂ ≤ (d + 1) * Inst.totalExt (fun (_ : Unit) => g) () x₁ := by
  have hm := (lemma_4_1_potential_monotone N τ Φ hΦ g Ψ hΨ t₁ t₂ ht₁ ht x₁ x₂ hx₁ hx₂).1
  obtain ⟨-, h2⟩ := hsand x₂ hx₂.1
  obtain ⟨h1, -⟩ := hsand x₁ hx₁.1
  have hd1 : 0 ≤ d + 1 := by linarith
  calc Inst.totalExt (fun (_ : Unit) => g) () x₂ ≤ (d + 1) * Ψ x₂ := h2
    _ ≤ (d + 1) * Ψ x₁ := mul_le_mul_of_nonneg_left hm hd1
    _ ≤ (d + 1) * Inst.totalExt (fun (_ : Unit) => g) () x₁ := mul_le_mul_of_nonneg_left h1 hd1
