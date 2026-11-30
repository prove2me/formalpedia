-- Prove2me | solution 1 for HansonWright.centeredQuadraticForm_eq_diagonal_add_offDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:06.426392+00:00
-- url     : https://prove2.me/submissions/5d480348-1718-485e-84f3-764ed38c792b

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_d1.hex_88.Thm_HansonWright_quadraticForm_eq_diag_add_offDiagonal
import Theorems.hex_f0.hex_19.Thm_HansonWright_integrable_randomQuadraticForm_offDiagonal_of_subgaussian
import Theorems.hex_f9.hex_45.Thm_HansonWright_integral_randomQuadraticForm_offDiagonal_eq_zero
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    centeredQuadraticForm μ A X =
      fun ω => diagonalCenteredQuadraticForm μ A X ω +
        quadraticForm (offDiagonalMatrix A) (fun i => X i ω) := by
  classical
  have hdiag_term_int : ∀ i, Integrable (fun ω => A i i * X i ω ^ 2) μ := by
    intro i
    exact ((integrable_pow_of_integrable_exp_mul
      (X := X i) (t := 1) one_ne_zero
      (by simpa using (hX_subG i).integrable_exp_mul 1)
      (by simpa using (hX_subG i).integrable_exp_mul (-1)) 2).const_mul (A i i))
  have hdiag_int :
      Integrable (fun ω => ∑ i, A i i * X i ω ^ 2) μ :=
    integrable_finsetSum _ fun i _ => hdiag_term_int i
  have hoff_int :
      Integrable (fun ω => quadraticForm (offDiagonalMatrix A) (fun i => X i ω)) μ :=
    integrable_randomQuadraticForm_offDiagonal_of_subgaussian A h_indep hX_subG
  have hqfun :
      (fun ω => randomQuadraticForm A X ω) =
        fun ω => (∑ i, A i i * X i ω ^ 2) +
          quadraticForm (offDiagonalMatrix A) (fun i => X i ω) := by
    ext ω
    exact quadraticForm_eq_diag_add_offDiagonal A (fun i => X i ω)
  ext ω
  unfold centeredQuadraticForm diagonalCenteredQuadraticForm
  rw [show randomQuadraticForm A X ω =
      (∑ i, A i i * X i ω ^ 2) +
        quadraticForm (offDiagonalMatrix A) (fun i => X i ω) by
        exact congrFun hqfun ω]
  rw [show (∫ ω, randomQuadraticForm A X ω ∂μ) =
      ∫ ω, (∑ i, A i i * X i ω ^ 2) +
        quadraticForm (offDiagonalMatrix A) (fun i => X i ω) ∂μ by rw [hqfun]]
  rw [integral_add hdiag_int hoff_int]
  have hoff_zero :
      ∫ a, quadraticForm (offDiagonalMatrix A) (fun i => X i a) ∂μ = 0 := by
    simpa [randomQuadraticForm] using
      integral_randomQuadraticForm_offDiagonal_eq_zero A h_indep hX_subG
  rw [hoff_zero]
  rw [integral_finsetSum]
  · calc
      (∑ i, A i i * X i ω ^ 2) + quadraticForm (offDiagonalMatrix A)
          (fun i => X i ω) - (∑ i, ∫ (ω : Ω), A i i * X i ω ^ 2 ∂μ + 0)
          = (∑ i, (A i i * X i ω ^ 2 -
              ∫ (ω : Ω), A i i * X i ω ^ 2 ∂μ)) +
              quadraticForm (offDiagonalMatrix A) (fun i => X i ω) := by
              let O : ℝ := quadraticForm (offDiagonalMatrix A) (fun i => X i ω)
              let f : Fin n → ℝ := fun i => A i i * X i ω ^ 2
              let g : Fin n → ℝ := fun i => ∫ (ω : Ω), A i i * X i ω ^ 2 ∂μ
              have hsum_sub : (∑ i, f i) - ∑ i, g i = ∑ i, (f i - g i) := by
                rw [← Finset.sum_sub_distrib]
              change (∑ i, f i) + O - (∑ i, g i + 0) =
                (∑ i, (f i - g i)) + O
              rw [← hsum_sub]
              ring
      _ = (∑ i, A i i * (X i ω ^ 2 - ∫ (ω : Ω), X i ω ^ 2 ∂μ)) +
            quadraticForm (offDiagonalMatrix A) (fun i => X i ω) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_const_mul]
          ring
  · intro i _
    exact hdiag_term_int i
end HansonWright
