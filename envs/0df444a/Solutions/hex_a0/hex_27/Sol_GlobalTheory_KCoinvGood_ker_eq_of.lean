-- Prove2me | solution 1 for GlobalTheory.KCoinvGood.ker_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:28:29.474469+00:00
-- url     : https://prove2.me/submissions/8c910206-5cc2-4f23-b217-5b61cee5b888

import Mathlib
set_option autoImplicit false

theorem solution {V P : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [Nontrivial P]
    (S A : Submodule ℂ V) (p : V →ₗ[ℂ] P) (hA : A ≤ LinearMap.ker p) (honto : S.map p = ⊤)
    (h : S ⊓ LinearMap.ker p = A ∨ S ⊓ LinearMap.ker p = S) : ∀ φ ∈ S, p φ = 0 ↔ φ ∈ A := by
  intro φ hφ
  rcases h with h | h
  · rw [← h]
    simp [Submodule.mem_inf, hφ, LinearMap.mem_ker]
  · exfalso
    have hS : S ≤ LinearMap.ker p := by rw [← h]; exact inf_le_right
    have : S.map p = ⊥ := by
      refine le_bot_iff.mp ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.mem_bot ℂ).mpr (hS hx)
    rw [this] at honto
    exact bot_ne_top honto
