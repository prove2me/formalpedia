-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_piecewise_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:49:40.930835+00:00
-- url     : https://prove2.me/submissions/c92defbe-d594-4cfc-a7bd-5d755d5e8de8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5c.hex_44.Thm_CarbonPricingTraffic_section_7_affine_support_intervals

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (xf : ℝ → N.Flow) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    let S : ℝ → Set N.Path := fun l =>
      {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
    let G : ℝ → ℝ := fun l => ∑ p, g0 p * xf l p
    (∀ l, 0 ≤ l → xf l ∈ N.WE1 τ g0 l) → (∀ l, 0 ≤ l → ∀ y ∈ N.WE1 τ g0 l, y = xf l) →
    ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧
      (∀ l, 0 ≤ l → S l ∈ F) ∧
      ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
        S (μ * l₁ + (1 - μ) * l₂) = S₀ ∧
        xf (μ * l₁ + (1 - μ) * l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
        G (μ * l₁ + (1 - μ) * l₂) = μ * G l₁ + (1 - μ) * G l₂ := by
  intro τ c S G hx huniq
  classical
  refine ⟨Finset.univ, ?_, fun l _ => Finset.mem_univ _, ?_⟩
  · rw [Finset.card_univ, Fintype.card_set]
  · intro S₀ _ l₁ l₂ μ h₁ h₂ hμ0 hμ1 hS₁ hS₂
    obtain ⟨hxeq, hSeq⟩ := section_7_affine_support_intervals N A b g0 xf hx huniq l₁ l₂ μ
      h₁ h₂ hμ0 hμ1 (hS₁.trans hS₂.symm)
    refine ⟨hSeq.trans hS₁, hxeq, ?_⟩
    show ∑ p, g0 p * xf (μ * l₁ + (1 - μ) * l₂) p =
      μ * ∑ p, g0 p * xf l₁ p + (1 - μ) * ∑ p, g0 p * xf l₂ p
    rw [hxeq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
