-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_10_3_basis_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:08.889133+00:00
-- url     : https://prove2.me/submissions/9313b44a-2dec-4ee3-856d-90c4187f16f4

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

theorem solution :
    (∀ K W X : Matrix (Fin 2) (Fin 2) ℂ, K.transpose * K = X →
      (K * W).transpose * (K * W) = W.transpose * X * W) ∧
    (∀ K W : Matrix (Fin 2) (Fin 2) ℂ, IsUnit K.det → IsUnit W.det →
      IsUnit (K * W).det) ∧
    (∀ (n : ℕ) (K : Matrix (Fin 2) (Fin 2) ℂ) (F : Matrix (Fin 2) (Fin n) ℂ), IsUnit K.det →
      K * (K⁻¹ * F) = F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K W X h
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K.transpose, h, Matrix.mul_assoc]
  · intro K W hK hW
    rw [Matrix.det_mul]; exact hK.mul hW
  · intro n K F hK
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv K hK, Matrix.one_mul]
