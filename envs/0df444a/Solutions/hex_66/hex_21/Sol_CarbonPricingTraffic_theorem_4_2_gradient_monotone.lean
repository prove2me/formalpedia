-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_gradient_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:04.520629+00:00
-- url     : https://prove2.me/submissions/c21453cc-ab46-4443-8d97-04bf5cd9b02d

import Mathlib

theorem solution {P : Type} [Fintype P] (Φ : (P → ℝ) → ℝ)
    (τ : (P → ℝ) → (P → ℝ)) (S : Set (P → ℝ)) (hΦ : ConvexOn ℝ S Φ)
    (hgrad : ∀ x ∈ S, ∀ y ∈ S,
      HasDerivWithinAt (fun t : ℝ => Φ (x + t • (y - x))) (τ x ⬝ᵥ (y - x)) (Set.Ici 0) 0) :
    (∀ x ∈ S, ∀ y ∈ S, Φ x + τ x ⬝ᵥ (y - x) ≤ Φ y) ∧
    (∀ x ∈ S, ∀ y ∈ S, 0 ≤ (τ x - τ y) ⬝ᵥ (x - y)) ∧
    (∀ x ∈ S, ∀ y ∈ S, τ x ⬝ᵥ (y - x) ≤ τ y ⬝ᵥ (y - x)) := by
  have first : ∀ x ∈ S, ∀ y ∈ S, Φ x + τ x ⬝ᵥ (y - x) ≤ Φ y := by
    intro x hx y hy
    set f : ℝ → ℝ := fun t => Φ (x + t • (y - x)) with hf
    have hmem : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • (y - x) ∈ S := by
      intro t ht
      have : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]
      exact hΦ.1 hx hy (by linarith [ht.2]) ht.1 (by ring)
    have hfc : ConvexOn ℝ (Set.Icc (0:ℝ) 1) f := by
      refine ⟨convex_Icc 0 1, ?_⟩
      intro a ha b hb α β hα hβ hαβ
      have e : x + (α * a + β * b) • (y - x)
          = α • (x + a • (y - x)) + β • (x + b • (y - x)) := by
        obtain rfl : β = 1 - α := by linarith
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      simp only [hf, smul_eq_mul]
      rw [e]
      exact hΦ.2 (hmem a ha) (hmem b hb) hα hβ hαβ
    have hd := (hgrad x hx y hy).mono (Set.Ioi_subset_Ici_self)
    have hsl := hfc.le_slope_of_hasDerivWithinAt_Ioi (x := 0) (y := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one hd
    rw [slope_def_field] at hsl
    simp only [hf, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hsl
    linarith
  refine ⟨first, ?_, ?_⟩
  · intro x hx y hy
    have h1 := first x hx y hy
    have h2 := first y hy x hx
    have e : (τ x - τ y) ⬝ᵥ (x - y) = -(τ x ⬝ᵥ (y - x)) - τ y ⬝ᵥ (x - y) := by
      rw [sub_dotProduct, ← neg_sub y x, dotProduct_neg]
    rw [e]; linarith
  · intro x hx y hy
    have h1 := first x hx y hy
    have h2 := first y hy x hx
    have e : τ y ⬝ᵥ (x - y) = -(τ y ⬝ᵥ (y - x)) := by
      rw [← neg_sub y x, dotProduct_neg]
    linarith
