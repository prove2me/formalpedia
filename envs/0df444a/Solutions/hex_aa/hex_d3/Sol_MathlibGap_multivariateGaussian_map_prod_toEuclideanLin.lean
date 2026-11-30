-- Prove2me | solution 1 for MathlibGap.multivariateGaussian_map_prod_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T18:11:03.753462+00:00
-- url     : https://prove2.me/submissions/0e5bdb36-f760-49ce-8ca2-3f7cc4db53aa

import Mathlib
import Theorems.hex_d6.hex_8a.Thm_MathlibGap_multivariateGaussian_map_toEuclideanLin

open MeasureTheory ProbabilityTheory
open scoped Matrix

theorem solution {n m p : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hAC : A * S * Cᵀ = 0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map
        (fun x => (Matrix.toEuclideanLin A x, Matrix.toEuclideanLin C x)) =
      (multivariateGaussian 0 (A * S * Aᵀ)).prod (multivariateGaussian 0 (C * S * Cᵀ)) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  set L1 := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  set L2 := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C)
  have hlaw : HasGaussianLaw (fun x => (L1 x, L2 x)) μ :=
    IsGaussian.hasGaussianLaw_id.map (L1.prod L2)
  have hcov : ∀ x y, cov[fun ω => inner ℝ x (L1 ω), fun ω => inner ℝ y (L2 ω); μ] = 0 := by
    intro x y
    have e1 : (fun ω => inner ℝ x (L1 ω)) = fun ω => inner ℝ (Matrix.toEuclideanLin Aᴴ x) ω := by
      funext ω; rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]; rfl
    have e2 : (fun ω => inner ℝ y (L2 ω)) = fun ω => inner ℝ (Matrix.toEuclideanLin Cᴴ y) ω := by
      funext ω; rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]; rfl
    rw [e1, e2, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    simp only [Matrix.toLpLin_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hAC, Matrix.zero_mulVec, dotProduct_zero]
  have hind : IndepFun L1 L2 μ := hlaw.indepFun_of_covariance_inner hcov
  rw [show (fun x => (Matrix.toEuclideanLin A x, Matrix.toEuclideanLin C x)) =
      fun x => (L1 x, L2 x) from rfl,
    (indepFun_iff_map_prod_eq_prod_map_map L1.continuous.aemeasurable
      L2.continuous.aemeasurable).1 hind,
    MathlibGap.multivariateGaussian_map_toEuclideanLin S hS, MathlibGap.multivariateGaussian_map_toEuclideanLin S hS]
