-- Prove2me | solution 1 for HansonWright.integral_exp_quadraticForm_cutMatrix_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:32.653845+00:00
-- url     : https://prove2.me/submissions/87d456d6-34d1-4021-b37d-1ceb68c01378

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_c7.hex_29.Thm_HansonWright_integrable_exp_inner_toEuclideanCLM_randomVector_prod
import Theorems.hex_eb.hex_f6.Thm_HansonWright_integral_exp_inner_toEuclideanCLM_randomVector_prod_le
import Theorems.hex_6c.hex_36.Thm_HansonWright_integral_exp_quadraticForm_cutMatrix_eq_prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall :
      (K ^ 2 * l ^ 2 / 2) * K ^ 2 * operatorNorm (cutMatrix A s) ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (l * quadraticForm (cutMatrix A s) (fun i => X i ω)) ∂μ ≤
      exp (exp 1 ^ 2 * l ^ 2 * K ^ 4 * frobeniusNorm (cutMatrix A s) ^ 2) := by
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i => (hX_subG i).aemeasurable
  have hprod_int :
      Integrable
        (fun p : Ω × Ω =>
          exp (l * inner ℝ
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (cutMatrix A s) (randomVector X p.1))
            (randomVector X p.2))) (μ.prod μ) :=
    integrable_exp_inner_toEuclideanCLM_randomVector_prod (cutMatrix A s)
      h_indep hX_subG (lt_of_le_of_lt hsmall (by norm_num))
  have heq :=
    integral_exp_quadraticForm_cutMatrix_eq_prod A s h_indep hX_meas hprod_int
  rw [heq]
  exact integral_exp_inner_toEuclideanCLM_randomVector_prod_le (cutMatrix A s)
    h_indep hX_subG hsmall
end HansonWright
