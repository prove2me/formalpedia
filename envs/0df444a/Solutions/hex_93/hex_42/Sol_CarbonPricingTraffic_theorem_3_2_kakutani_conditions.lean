-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_2_kakutani_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:18:28.764564+00:00
-- url     : https://prove2.me/submissions/cd5639f7-cd93-42b7-a2a4-8a2bfa71cd29

import Mathlib

open Filter Topology in
theorem solution {P : Type} [Fintype P] (S : Set (P → ℝ))
    (τ : (P → ℝ) → P → ℝ) :
    (Convex ℝ S → ∀ u : P → ℝ,
      Convex ℝ {x | x ∈ S ∧ ∀ y ∈ S, ∑ p, τ u p * x p ≤ ∑ p, τ u p * y p}) ∧
    (Continuous τ → ∀ (u x : ℕ → P → ℝ) (us xs : P → ℝ),
      Filter.Tendsto u Filter.atTop (nhds us) → Filter.Tendsto x Filter.atTop (nhds xs) →
      (∀ n, ∀ y ∈ S, ∑ p, τ (u n) p * x n p ≤ ∑ p, τ (u n) p * y p) →
      ∀ y ∈ S, ∑ p, τ us p * xs p ≤ ∑ p, τ us p * y p) := by
  refine ⟨fun hS u => ?_, fun hτ u x us xs hu hx hmin y hy => ?_⟩
  · intro a ha b hb s t hs ht hst
    refine ⟨hS ha.1 hb.1 hs ht hst, fun y hy => ?_⟩
    have e : ∑ p, τ u p * (s • a + t • b) p = s * ∑ p, τ u p * a p + t * ∑ p, τ u p * b p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    have h1 := ha.2 y hy
    have h2 := hb.2 y hy
    calc s * ∑ p, τ u p * a p + t * ∑ p, τ u p * b p
        ≤ s * ∑ p, τ u p * y p + t * ∑ p, τ u p * y p := by
          gcongr
      _ = ∑ p, τ u p * y p := by rw [← add_mul, hst, one_mul]
  · have hτu : Tendsto (fun n => τ (u n)) atTop (𝓝 (τ us)) := (hτ.tendsto us).comp hu
    have hL : Tendsto (fun n => ∑ p, τ (u n) p * x n p) atTop (𝓝 (∑ p, τ us p * xs p)) :=
      tendsto_finset_sum _ fun p _ =>
        (tendsto_pi_nhds.1 hτu p).mul (tendsto_pi_nhds.1 hx p)
    have hR : Tendsto (fun n => ∑ p, τ (u n) p * y p) atTop (𝓝 (∑ p, τ us p * y p)) :=
      tendsto_finset_sum _ fun p _ => (tendsto_pi_nhds.1 hτu p).mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hL hR fun n => hmin n y hy
