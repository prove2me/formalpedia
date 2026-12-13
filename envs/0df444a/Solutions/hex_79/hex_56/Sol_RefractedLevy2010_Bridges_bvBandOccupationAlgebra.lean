-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandOccupationAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:07:05.034805+00:00
-- url     : https://prove2.me/submissions/ae088f56-5009-47e6-bee5-6d677e2f5224

import Mathlib

theorem solution (p k w : ℝ → ℝ) (b a D β R : ℝ) (hβ : β ≠ 0) (hWa : w a ≠ 0)
    (hBelow : ∀ x ≤ b, p x = w x*R-k x)
    (hAboveAtBoundary : p b = β*D-k b + (w b-β*w a)*R)
    (hAbove : ∀ x ≥ b, x ≤ a → ∃ t : ℝ, p x = t*D-k x + (w x-t*w a)*R) :
    R = D/w a ∧ ∀ x ≤ a, p x = w x/w a*D-k x := by
  have he : β*(D-w a*R) = 0 := by
    have hh := hBelow b le_rfl
    rw [hh] at hAboveAtBoundary
    linear_combination -hAboveAtBoundary
  have hq : R = D/w a := by
    apply (eq_div_iff hWa).2
    have H := (mul_eq_zero.mp he).resolve_left hβ
    nlinarith
  refine ⟨hq,?_⟩
  intro x hxa
  by_cases hx : x ≤ b
  · rw [hBelow x hx,hq]
    ring
  · obtain ⟨t,ht⟩ := hAbove x (le_of_not_ge hx) hxa
    rw [ht,hq]
    field_simp [hWa]
    <;> ring
