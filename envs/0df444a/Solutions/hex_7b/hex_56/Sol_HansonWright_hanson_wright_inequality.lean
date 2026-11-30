-- Prove2me | solution 1 for HansonWright.hanson_wright_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:41.60155+00:00
-- url     : https://prove2.me/submissions/9464ba62-9cf4-46fe-9dad-46403b2e093f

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
import Theorems.hex_40.hex_fb.Thm_HansonWright_hasHansonWrightMGF_of_subgaussian
import Theorems.hex_92.hex_91.Thm_HansonWright_two_sided_tail_of_cgf_bound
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
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K C t : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hC_domain : 4 * exp 1 ≤ C)
    (hC_diag_quad : 8 * exp 1 ^ 3 ≤ C)
    (hC_offdiag_domain : 16 * exp 1 ≤ C ^ 2)
    (hC_offdiag_quad : 64 * exp 1 ^ 2 ≤ C)
    (hF : 0 < frobeniusNorm A) (hOp : 0 < operatorNorm A)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (ht : 0 ≤ t) :
    (μ {ω | t ≤ |centeredQuadraticForm μ A X ω|}).toReal ≤
      2 * exp (-(1 / (4 * C)) *
        min (t ^ 2 / (K ^ 4 * frobeniusNorm A ^ 2))
          (t / (K ^ 2 * operatorNorm A))) := by
  have hHW : HasHansonWrightMGF μ A X K C :=
    hasHansonWrightMGF_of_subgaussian hK hC hC_domain hC_diag_quad
      hC_offdiag_domain hC_offdiag_quad hOp h_indep hX_subG
  have hv : 0 < K ^ 4 * frobeniusNorm A ^ 2 := by positivity
  have hb : 0 < K ^ 2 * operatorNorm A := by positivity
  exact two_sided_tail_of_cgf_bound hC hv hb
    (Y := centeredQuadraticForm μ A X)
    (fun l hl => by
      have hl' : |l| ≤ (2 * C * K ^ 2 * operatorNorm A)⁻¹ := by
        convert hl using 2
        ring
      simpa [mul_assoc, mul_left_comm, mul_comm] using hHW.1 l hl')
    (fun l hl => by
      have hl' : |l| ≤ (2 * C * K ^ 2 * operatorNorm A)⁻¹ := by
        convert hl using 2
        ring
      exact hHW.2 l hl') ht
end HansonWright
