-- Prove2me | solution 1 for LefebvreLemmas.geo_convex_increments_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:26:12.19657+00:00
-- url     : https://prove2.me/submissions/c70cdc68-589c-42cf-855c-17a7d6b7ed06

import Mathlib

set_option autoImplicit false
theorem solution {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x y h : ℝ} (hxy : x ≤ y) (hh : 0 ≤ h) :
    f (x + h) - f x ≤ f (y + h) - f y := by
  have chord {a b z : ℝ} (ha : a ∈ (Set.univ : Set ℝ)) (hb : b ∈ (Set.univ : Set ℝ)) (h₁ : a ≤ z) (h₂ : z ≤ b) : (b-a)*f z ≤ (b-z)*f a+(z-a)*f b := by
    rcases h₁.lt_or_eq with h|h
    · rcases h₂.lt_or_eq with h'|h'
      · exact hf.secant_mono_aux1 ha hb h h'
      · rw [h'] <;> ring_nf <;> exact le_rfl
    · rw [← h] <;> ring_nf <;> exact le_rfl
  rcases hh.lt_or_eq with ht|ht
  · have hpos : 0 < y+h-x := by linarith
    apply le_of_mul_le_mul_left ?_ hpos
    have h₁ := chord (Set.mem_univ x) (Set.mem_univ (y+h)) (z := x+h) (by linarith) (by linarith)
    have h₂ := chord (Set.mem_univ x) (Set.mem_univ (y+h)) (z := y) hxy (by linarith)
    linear_combination h₁ + h₂
  · simp [← ht]
