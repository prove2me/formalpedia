-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_9_basis_invariants
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:58.133693+00:00
-- url     : https://prove2.me/submissions/11296aff-6ebb-47b2-902e-10d23640760e

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

theorem solution :
    (∀ (D A : Matrix (Fin 2) (Fin 2) ℂ) (l μ : ℂ),
      Dᵀ * !![(0 : ℂ), 1; 1, 0] * D = l • !![(0 : ℂ), 1; 1, 0] →
      Aᵀ * !![(0 : ℂ), 1; 1, 0] * A = μ • !![(0 : ℂ), 1; 1, 0] →
      (D * A)ᵀ * !![(0 : ℂ), 1; 1, 0] * (D * A) = (l * μ) • !![(0 : ℂ), 1; 1, 0]) ∧
    (∀ (A V : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ), IsUnit A.det → μ ≠ 0 →
      Aᵀ * !![(0 : ℂ), 1; 1, 0] * A = μ • !![(0 : ℂ), 1; 1, 0] →
      (A⁻¹)ᵀ * !![(0 : ℂ), 1; 1, 0] * A⁻¹ = μ⁻¹ • !![(0 : ℂ), 1; 1, 0] ∧
      (A⁻¹ * V)ᵀ * !![(0 : ℂ), 1; 1, 0] * (A⁻¹ * V) =
        μ⁻¹ • (Vᵀ * !![(0 : ℂ), 1; 1, 0] * V)) ∧
    (∀ (D A T : Matrix (Fin 2) (Fin 2) ℂ), IsUnit D.det → IsUnit A.det →
      (D * A)⁻¹ * (D * T * D⁻¹) * (D * A) = A⁻¹ * T * A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D A l μ hD hA
    rw [Matrix.transpose_mul]
    calc Aᵀ * Dᵀ * !![(0 : ℂ), 1; 1, 0] * (D * A)
        = Aᵀ * (Dᵀ * !![(0 : ℂ), 1; 1, 0] * D) * A := by simp only [Matrix.mul_assoc]
      _ = (l * μ) • !![(0 : ℂ), 1; 1, 0] := by
        rw [hD, Matrix.mul_smul, Matrix.smul_mul, hA, smul_smul, mul_comm]
  · intro A V μ hA hμ h
    have hinv : (A⁻¹)ᵀ * !![(0 : ℂ), 1; 1, 0] * A⁻¹ = μ⁻¹ • !![(0 : ℂ), 1; 1, 0] := by
      have hAT : IsUnit (Aᵀ).det := by rwa [Matrix.det_transpose]
      have e : !![(0 : ℂ), 1; 1, 0] = (A⁻¹)ᵀ * (μ • !![(0 : ℂ), 1; 1, 0]) * A⁻¹ := by
        rw [← h, Matrix.transpose_nonsing_inv]
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hAT, Matrix.one_mul]
      rw [Matrix.mul_smul, Matrix.smul_mul] at e
      have h2 : μ⁻¹ • !![(0 : ℂ), 1; 1, 0] = (A⁻¹)ᵀ * !![(0 : ℂ), 1; 1, 0] * A⁻¹ := by
        conv_lhs => rw [e]
        rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      exact h2.symm
    refine ⟨hinv, ?_⟩
    rw [Matrix.transpose_mul]
    calc Vᵀ * (A⁻¹)ᵀ * !![(0 : ℂ), 1; 1, 0] * (A⁻¹ * V)
        = Vᵀ * ((A⁻¹)ᵀ * !![(0 : ℂ), 1; 1, 0] * A⁻¹) * V := by simp only [Matrix.mul_assoc]
      _ = μ⁻¹ • (Vᵀ * !![(0 : ℂ), 1; 1, 0] * V) := by
        rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  · intro D A T hD hA
    rw [Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left D _ hD]
    rw [Matrix.nonsing_inv_mul_cancel_left D _ hD]
