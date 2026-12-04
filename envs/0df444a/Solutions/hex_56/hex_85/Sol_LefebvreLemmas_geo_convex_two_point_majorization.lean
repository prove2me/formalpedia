-- Prove2me | solution 1 for LefebvreLemmas.geo_convex_two_point_majorization
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:25:43.463821+00:00
-- url     : https://prove2.me/submissions/5e114858-3d53-42db-bff6-c87452e1f686

import Mathlib

set_option autoImplicit false
theorem solution {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hax : a ≤ x) (hxb : x ≤ b) (hay : a ≤ y) (hyb : y ≤ b)
    (hs : x + y = a + b) : f x + f y ≤ f a + f b := by
  have chord {A B z : ℝ} (ha : A ∈ Set.Icc a b) (hb : B ∈ Set.Icc a b) (h₁ : A ≤ z) (h₂ : z ≤ B) : (B-A)*f z ≤ (B-z)*f A+(z-A)*f B := by
    rcases h₁.lt_or_eq with h|h
    · rcases h₂.lt_or_eq with h'|h'
      · exact hf.secant_mono_aux1 ha hb h h'
      · rw [h'] <;> ring_nf <;> exact le_rfl
    · rw [← h] <;> ring_nf <;> exact le_rfl
  have hab : a ≤ b := hax.trans hxb
  by_cases eq : a = b
  · have ex : x = a := by linarith
    have ey : y = a := by linarith
    simp [ex, ey, eq]
  have hpos : 0 < b-a := by exact sub_pos.mpr (lt_of_le_of_ne hab eq)
  apply le_of_mul_le_mul_left ?_ hpos
  have hx := chord (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hax hxb
  have hy := chord (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hay hyb
  linear_combination hx + hy - (f a - f b)*hs
