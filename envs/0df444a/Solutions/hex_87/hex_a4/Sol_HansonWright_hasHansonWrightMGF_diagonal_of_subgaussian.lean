-- Prove2me | solution 1 for HansonWright.hasHansonWrightMGF_diagonal_of_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:39.677153+00:00
-- url     : https://prove2.me/submissions/02d8a4aa-5a03-4462-bcdf-4d9d242b2b5d

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_66.hex_26.Thm_HansonWright_diagonalCenteredQuadraticForm_cgf_le
import Theorems.hex_2b.hex_f0.Thm_HansonWright_diagonalCenteredQuadraticForm_integrable_exp
import Theorems.hex_d1.hex_ce.Thm_HansonWright_centeredQuadraticForm_eq_diagonalCentered_of_offdiag_eq_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hC_domain : exp 1 ≤ C) (hC_quad : 2 * exp 1 ^ 3 ≤ C)
    (hOp : 0 < operatorNorm A)
    (hA_diag : ∀ i j, i ≠ j → A i j = 0)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    HasHansonWrightMGF μ A X K C := by
  have hcenter_eq :
      centeredQuadraticForm μ A X = diagonalCenteredQuadraticForm μ A X :=
    centeredQuadraticForm_eq_diagonalCentered_of_offdiag_eq_zero hA_diag hX_subG
  refine ⟨?_, ?_⟩
  · intro l hl
    rw [hcenter_eq]
    exact diagonalCenteredQuadraticForm_cgf_le hK hC hC_domain hC_quad hOp h_indep hX_subG hl
  · intro l hl
    rw [hcenter_eq]
    exact diagonalCenteredQuadraticForm_integrable_exp hK hC hC_domain hOp h_indep hX_subG hl
end HansonWright
