-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.spike_support_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:06.462569+00:00
-- url     : https://prove2.me/submissions/04dcc45d-0032-47cc-80f8-19a3fd01586e

import Mathlib
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.SIaux
theorem invariance {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ) (lam : ℂ)
    (ν : Matrix n n ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hν : ν.PosSemidef)
    (hψν : star ψ ⬝ᵥ (ν *ᵥ ψ) = 0) :
    ν *ᵥ ψ = 0 ∧ (lam • vecMulVec ψ (star ψ) + ν) *ᵥ ψ = lam • ψ ∧
      ∀ x : n → ℂ, star ψ ⬝ᵥ x = 0 → star ψ ⬝ᵥ ((lam • vecMulVec ψ (star ψ) + ν) *ᵥ x) = 0 := by
  have h0 : ν *ᵥ ψ = 0 := (hν.dotProduct_mulVec_zero_iff ψ).1 hψν
  have hmv : ∀ x, (lam • vecMulVec ψ (star ψ) + ν) *ᵥ x = (lam * (star ψ ⬝ᵥ x)) • ψ + ν *ᵥ x := by
    intro x
    simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  refine ⟨h0, ?_, ?_⟩
  · rw [hmv, hψ, h0, mul_one, add_zero]
  · intro x hx
    rw [hmv, hx, mul_zero, zero_smul, zero_add, dotProduct_mulVec]
    have : star ψ ᵥ* ν = star (ν *ᵥ ψ) := by rw [star_mulVec, hν.isHermitian.eq]
    rw [this, h0, star_zero, zero_dotProduct]
end QuantumOnePCA369.PauliPCA.SIaux
open Matrix in
open scoped ComplexOrder in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ) (lam : ℂ) (ν : Matrix n n ℂ), star ψ ⬝ᵥ ψ = 1 → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → ν *ᵥ ψ = 0 ∧ (lam • vecMulVec ψ (star ψ) + ν) *ᵥ ψ = lam • ψ ∧ ∀ x : n → ℂ, star ψ ⬝ᵥ x = 0 → star ψ ⬝ᵥ ((lam • vecMulVec ψ (star ψ) + ν) *ᵥ x) = 0 := by
  intro n _ _ ψ lam ν hψ hν hψν
  exact QuantumOnePCA369.PauliPCA.SIaux.invariance ψ lam ν hψ hν hψν
