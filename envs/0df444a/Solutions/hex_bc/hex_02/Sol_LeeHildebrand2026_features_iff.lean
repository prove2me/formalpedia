-- Prove2me | solution 1 for LeeHildebrand2026.features_iff
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:22:39.284706+00:00
-- url     : https://prove2.me/submissions/2687dd8b-ff66-4523-81a1-54094ac1c885

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

open Finset LeeHildebrand2026

theorem solution {a b K : ℕ} (M : Fin a → Fin b → ℝ) (S : Finset (Fin a))
    (φ : Fin b → (Fin K → ℝ)) (f : Fin a → ℝ) (g : Fin a → Fin K → ℝ)
    (hM : ∀ x j, M x j = f x + ∑ k, g x k * φ j k) :
    PricingFeasible M S ↔ ∃ x, x ∉ S ∧ ∃ v ∈ convexHull ℝ (Set.range φ),
      ∀ s ∈ S, f s + ∑ k, g s k * v k ≤ f x + ∑ k, g x k * v k := by
  -- the payoff against a belief `μ` only depends on the mean feature vector `∑ j, μ j • φ j`
  have key : ∀ μ : Fin b → ℝ, IsMixed μ → ∀ x,
      rowPay M x μ = f x + ∑ k, g x k * (∑ j, μ j • φ j) k := by
    intro μ hμ x
    unfold rowPay
    simp only [hM, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · rintro ⟨x, hx, μ, hμ, h⟩
    refine ⟨x, hx, ∑ j, μ j • φ j, ?_, ?_⟩
    · exact (convex_convexHull ℝ _).sum_mem (fun j _ => hμ.1 j) hμ.2
        (fun j _ => subset_convexHull ℝ _ (Set.mem_range_self j))
    · intro s hs
      rw [← key μ hμ s, ← key μ hμ x]
      exact h s hs
  · rintro ⟨x, hx, v, hv, h⟩
    rw [convexHull_range_eq_exists_affineCombination] at hv
    obtain ⟨t, w, hw0, hw1, rfl⟩ := hv
    classical
    have hμ : IsMixed (fun j => if j ∈ t then w j else 0) := by
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j ∈ t
        · simpa [hj] using hw0 j hj
        · simp [hj]
      · simpa [Finset.sum_ite_mem] using hw1
    have hv : t.affineCombination ℝ φ w = ∑ j, (if j ∈ t then w j else 0) • φ j := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      simp [ite_smul, Finset.sum_ite_mem]
    refine ⟨x, hx, _, hμ, fun s hs => ?_⟩
    rw [key _ hμ s, key _ hμ x, ← hv]
    exact h s hs
