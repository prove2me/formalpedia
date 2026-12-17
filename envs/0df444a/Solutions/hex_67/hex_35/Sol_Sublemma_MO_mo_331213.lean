-- Prove2me | solution 1 for Sublemma.MO.mo_331213
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:28.510366+00:00
-- url     : https://prove2.me/submissions/199a4841-33ee-43bd-9eda-8904473b0e34

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (p₁ p₂ u₁ φ φ₁ : ℝ), 0 ≤ φ → 0 ≤ p₂ →
    p₁*u₁*φ₁ ≤ u₁*(φ₁*p₁+φ*p₂*u₁) := by
  intro p₁ p₂ u₁ φ φ₁ hφ hp₂
  nlinarith [mul_nonneg (mul_nonneg hφ hp₂) (sq_nonneg u₁)]
