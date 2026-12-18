-- Prove2me | solution 1 for CarbonPricingTraffic.externality_affine_on_state
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:08:42.895622+00:00
-- url     : https://prove2.me/submissions/200c0d76-e722-47a6-ba28-ed8c9b83d8d6

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Theorems.hex_be.hex_f3.Thm_CarbonPricingTraffic_lemma_5_4_structure
import Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed)
    (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1)) (t₁ t₂ : ℝ)
    (h₁ : t₁ ∈ N.stateInterval hN S ℓ) (h₂ : t₂ ∈ N.stateInterval hN S ℓ) (θ : ℝ) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (x₁ x₂ x : N.PFlow) (hx₁ : x₁ ∈ N.WEq hN t₁) (hx₂ : x₂ ∈ N.WEq hN t₂)
    (hx : x ∈ N.WEq hN (θ * t₁ + (1 - θ) * t₂)) :
    N.Gx x = θ * N.Gx x₁ + (1 - θ) * N.Gx x₂ := by
  obtain ⟨hA, -, hC⟩ := lemma_5_4_structure N hN S ℓ
  obtain ⟨y₁, π₁, hy₁P, hy₁W⟩ := hA t₁ h₁
  obtain ⟨y₂, π₂, hy₂P, hy₂W⟩ := hA t₂ h₂
  have ht₁ : 0 ≤ t₁ := hy₁P.2.1
  have ht₂ : 0 ≤ t₂ := hy₂P.2.1
  have hcomb := hC y₁ y₂ π₁ π₂ t₁ t₂ hy₁P hy₂P θ hθ₀ hθ₁
  have ht : 0 ≤ θ * t₁ + (1 - θ) * t₂ := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  have e0 := (equilibrium_edge_loads_unique N hN _ ht x _ hx hcomb).2
  have e1 := (equilibrium_edge_loads_unique N hN t₁ ht₁ x₁ y₁ hx₁ hy₁W).2
  have e2 := (equilibrium_edge_loads_unique N hN t₂ ht₂ x₂ y₂ hx₂ hy₂W).2
  have hlin : N.Gx (θ • y₁ + (1 - θ) • y₂) = θ * N.Gx y₁ + (1 - θ) * N.Gx y₂ := by
    simp only [PANetwork.Gx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun ip _ => by ring
  rw [e0, hlin, e1, e2]
