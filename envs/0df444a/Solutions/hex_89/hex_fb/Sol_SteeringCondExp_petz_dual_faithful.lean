-- Prove2me | solution 1 for SteeringCondExp.petz_dual_faithful
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:45:31.073032+00:00
-- url     : https://prove2.me/submissions/6caae9bb-2f2e-4610-bed0-4458fac7a441

import Mathlib
import Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar

open SteeringCondExp.JBWStarAlgebra
open scoped ComplexOrder

open SteeringCondExp

namespace P2M_89fb1c23

/-- A positive sesquilinear form (conjugate linear in the first argument) is Hermitian. -/
theorem herm {A : Type*} [AddCommGroup A] [Module ℂ A] (s : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ)
    (hs : ∀ x, 0 ≤ s x x) (x y : A) : s x y = starRingEnd ℂ (s y x) := by
  have h1 := (Complex.nonneg_iff.mp (hs (x + y))).2
  have h2 := (Complex.nonneg_iff.mp (hs (x + Complex.I • y))).2
  have hx := (Complex.nonneg_iff.mp (hs x)).2
  have hy := (Complex.nonneg_iff.mp (hs y)).2
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_I, RingHom.id_apply, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h1 h2
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

end P2M_89fb1c23

theorem solution {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]
    (ϕ : N → ℂ) (ω : M → ℂ) (hϕ : IsNormalState ϕ) (hω : IsNormalState ω)
    (hϕf : IsFaithfulFun ϕ) (hωf : IsFaithfulFun ω)
    (α : N →ₗ[ℂ] M) (hα : IsNUP α) (hαs : IsStatePreserving α ϕ ω)
    (β : M →ₗ[ℂ] N) (hβ : IsPetzDual α β ϕ ω) :
    IsFaithfulMap β := by
  obtain ⟨sω, sϕ, ⟨⟨hpos, -⟩, hω1⟩, -, hrel⟩ := hβ
  intro x hx hβx
  apply hωf x hx
  have hunit : α jone = jone := hα.2.1
  have h1 : sω x jone = 0 := by
    have h := hrel x jone
    rw [hunit] at h
    rw [h, hβx, map_zero, LinearMap.zero_apply]
  rw [← hω1 x, P2M_89fb1c23.herm sω hpos jone x, h1, map_zero]

