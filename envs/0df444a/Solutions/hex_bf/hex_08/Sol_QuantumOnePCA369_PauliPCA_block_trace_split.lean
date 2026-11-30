-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.block_trace_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:06:23.920053+00:00
-- url     : https://prove2.me/submissions/40c39065-5bce-415f-a9ac-d41891d16b13

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.TSaux
theorem quad_split {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) (ψ : n → ℂ) :
    star ψ ⬝ᵥ ψ = star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ) +
      star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) := by
  have hP : (1 - Ut * Utᴴ)ᴴ * (1 - Ut * Utᴴ) = 1 - Ut * Utᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have : Ut * Utᴴ * (Ut * Utᴴ) = Ut * Utᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Utᴴ, hU, Matrix.one_mul]
    rw [this]; abel
  have h1 : star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ) = star ψ ⬝ᵥ ((Ut * Utᴴ) *ᵥ ψ) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) =
      star ψ ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) := by
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, hP]
  rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
theorem block_trace_split {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) (ψ : n → ℂ) (ν : Matrix n n ℂ) (lam : ℝ) :
    ((lam : ℂ) • vecMulVec ψ (star ψ) + ν).trace.re =
      lam * (star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ)).re +
        lam * (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re + ν.trace.re := by
  have ht : (vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ := by
    rw [trace_vecMulVec, dotProduct_comm]
  rw [trace_add, trace_smul, ht, quad_split Ut hU ψ, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul, Complex.add_re]
  ring
end QuantumOnePCA369.PauliPCA.TSaux
open Matrix in
theorem solution :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (Ut : Matrix n m ℂ), Utᴴ * Ut = 1 → ∀ (ψ : n → ℂ) (ν : Matrix n n ℂ) (lam : ℝ), ((lam : ℂ) • vecMulVec ψ (star ψ) + ν).trace.re = lam * (star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ)).re + lam * (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re + ν.trace.re := by
  intro n m _ _ _ _ Ut hU ψ ν lam
  exact QuantumOnePCA369.PauliPCA.TSaux.block_trace_split Ut hU ψ ν lam
