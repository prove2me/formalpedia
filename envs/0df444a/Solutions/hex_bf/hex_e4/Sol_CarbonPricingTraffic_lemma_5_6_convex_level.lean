-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6_convex_level
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:46.292523+00:00
-- url     : https://prove2.me/submissions/d7668982-4e70-4534-8db1-dd8acc8445cc

import Mathlib

theorem solution {X : Type} [AddCommGroup X] [Module ℝ X] (W : Set X)
    (hW : Convex ℝ W) (G : X →ₗ[ℝ] ℝ) (B : ℝ) (y z : X) (hy : y ∈ W) (hz : z ∈ W)
    (hyB : G y ≤ B) (hzB : B ≤ G z) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ • y + (1 - θ) • z ∈ W ∧ G (θ • y + (1 - θ) • z) = B := by
  have hlin : ∀ θ : ℝ, G (θ • y + (1 - θ) • z) = θ * G y + (1 - θ) * G z := fun θ => by
    simp [map_add, map_smul, smul_eq_mul]
  rcases eq_or_lt_of_le (hyB.trans hzB) with heq | hlt
  · -- G y = G z = B
    refine ⟨1, zero_le_one, le_rfl, ?_, ?_⟩
    · simpa using hy
    · rw [hlin]; simp only [sub_self, zero_mul, add_zero, one_mul]; linarith
  · set θ := (G z - B) / (G z - G y) with hθ
    have hd : 0 < G z - G y := by linarith
    have h0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
    have h1 : θ ≤ 1 := by rw [div_le_one hd]; linarith
    refine ⟨θ, h0, h1, hW hy hz h0 (by linarith) (by ring), ?_⟩
    rw [hlin, hθ]
    field_simp
    ring
