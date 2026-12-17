-- Prove2me | solution 1 for Sublemma.MO.mo_139793
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:31.15049+00:00
-- url     : https://prove2.me/submissions/e93834de-5872-4a72-b4a0-fa2c7e7c3f02

import Mathlib

set_option autoImplicit false

/-!
# mo-139793: twisted conjugation and the norm map `a ↦ a σ(a)`

With `σ² = id`, `σ(u⁻¹ a σu) = σ(u)⁻¹ σ(a) u`, so the product telescopes to `u⁻¹ (a σ(a)) u`.
-/

-- Problem: MathOverflow 139793
-- Credit: @SulkBash

theorem solution : ∀ (G : Type*) [Group G] (σ : G ≃* G),
    (∀ x, σ (σ x) = x) → ∀ a u : G,
    (u⁻¹*a*σ u) * σ (u⁻¹*a*σ u) = u⁻¹ * (a*σ a) * u := by
  intro G _ σ hσ a u
  simp only [map_mul, map_inv, hσ]
  group
