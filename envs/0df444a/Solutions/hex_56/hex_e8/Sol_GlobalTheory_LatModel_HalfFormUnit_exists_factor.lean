-- Prove2me | solution 1 for GlobalTheory.LatModel.HalfFormUnit.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:14:14.150022+00:00
-- url     : https://prove2.me/submissions/0484ba33-3fa3-43c8-a099-e66c0b3f4f54

import Mathlib

theorem solution {R : Type} [CommRing R] [IsDomain R] {H M : Type*} [AddCommGroup H] [Module R H] [AddCommGroup M]
    [Module R M] (π : H →ₗ[R] M) (hπ : Function.Surjective π) (f : H →ₗ[R] R) (e : M →ₗ[R] R) {s : R} (hs : s ≠ 0)
    (h : ∀ x, s * f x = e (π x)) : ∃ ℓ : M →ₗ[R] R, ∀ x, ℓ (π x) = f x := by
  have hker : LinearMap.ker π ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := h x
    rw [hx, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hs
  refine ⟨(Submodule.liftQ (LinearMap.ker π) f hker).comp (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap, fun x => ?_⟩
  have : (LinearMap.quotKerEquivOfSurjective π hπ).symm (π x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp [this]
