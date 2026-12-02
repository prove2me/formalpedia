-- Prove2me | solution 1 for GlobalTheory.T.det_matrix_sandwich_linear_map
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:22.533895+00:00
-- url     : https://prove2.me/submissions/69df0f7a-0de7-4378-89ee-faff963c9b06

import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Complex.Norm

open Matrix
open scoped BigOperators
set_option autoImplicit false

private noncomputable def rightMap (j : ℕ) (B : Matrix (Fin j) (Fin j) ℂ) :
    (Fin j → Fin j → ℂ) →ₗ[ℂ] (Fin j → Fin j → ℂ) :=
  LinearMap.pi (fun i : Fin j => (Matrix.toLin' B.transpose).comp (LinearMap.proj i))

private theorem rightMap_apply (j : ℕ) (B h : Matrix (Fin j) (Fin j) ℂ) :
    rightMap j B h = h * B := by
  funext i k
  change (∑ x, B x k * h i x) = ∑ x, h i x * B x k
  simp only [mul_comm]

private theorem right_det (j : ℕ) (B : Matrix (Fin j) (Fin j) ℂ) :
    (rightMap j B).det = B.det ^ j := by
  unfold rightMap
  rw [LinearMap.det_pi]
  simp [LinearMap.det_toLin']

private def flipMap (j : ℕ) :
    (Fin j → Fin j → ℂ) ≃ₗ[ℂ] (Fin j → Fin j → ℂ) where
  toFun := Function.swap
  invFun := Function.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def leftMap (j : ℕ) (A : Matrix (Fin j) (Fin j) ℂ) :
    (Fin j → Fin j → ℂ) →ₗ[ℂ] (Fin j → Fin j → ℂ) :=
  (flipMap j).toLinearMap.comp ((rightMap j A.transpose).comp (flipMap j).symm.toLinearMap)

private theorem leftMap_apply (j : ℕ) (A h : Matrix (Fin j) (Fin j) ℂ) :
    leftMap j A h = A * h := by
  change Matrix.transpose (rightMap j A.transpose h.transpose) = A * h
  rw [rightMap_apply, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

private theorem left_det (j : ℕ) (A : Matrix (Fin j) (Fin j) ℂ) :
    (leftMap j A).det = A.det ^ j := by
  unfold leftMap
  rw [LinearMap.det_conj]
  simpa using right_det j A.transpose

theorem solution : ∀ (ι : Type) [Fintype ι] (j : ℕ)
    (A B : ι → Matrix (Fin j) (Fin j) ℂ)
    (L : (ι → Fin j → Fin j → ℂ) →ₗ[ℝ] (ι → Fin j → Fin j → ℂ)),
    (∀ h w, Matrix.of (L h w) = A w * Matrix.of (h w) * B w) →
    LinearMap.det L = ∏ w, (‖(A w).det‖ ^ 2 * ‖(B w).det‖ ^ 2) ^ j := by
  classical
  intro ι _ j A B L hL
  let F : (ι → Fin j → Fin j → ℂ) →ₗ[ℂ] (ι → Fin j → Fin j → ℂ) :=
    LinearMap.pi (fun w => ((rightMap j (B w)).comp (leftMap j (A w))).comp (LinearMap.proj w))
  have hLF : L = F.restrictScalars ℝ := by
    apply LinearMap.ext
    intro h
    funext w
    change L h w = rightMap j (B w) (leftMap j (A w) (h w))
    erw [rightMap_apply, leftMap_apply]
    exact hL h w
  rw [hLF, LinearMap.det_restrictScalars]
  dsimp [F]
  rw [LinearMap.det_pi]
  simp [LinearMap.det_comp, right_det, left_det, map_prod, map_mul, map_pow,
    Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, mul_pow, mul_comm]

#print axioms solution
