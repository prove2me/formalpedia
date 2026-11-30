-- Prove2me | solution 1 for HansonWright.bounded_hansonWright_cgf_constant_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:41.40845+00:00
-- url     : https://prove2.me/submissions/5474fb6e-3881-48c5-8944-d26fd4f5cf80

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {K C : ℝ}
    (hC_bound : 2 * entrywiseL1Norm A ^ 2 ≤ C * frobeniusNorm A ^ 2) (l : ℝ) :
    2 * (K ^ 2 * entrywiseL1Norm A) ^ 2 * l ^ 2 ≤
      C * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by
  have hmul : 0 ≤ K ^ 4 * l ^ 2 := by positivity
  calc 2 * (K ^ 2 * entrywiseL1Norm A) ^ 2 * l ^ 2
      = (2 * entrywiseL1Norm A ^ 2) * (K ^ 4 * l ^ 2) := by ring
    _ ≤ (C * frobeniusNorm A ^ 2) * (K ^ 4 * l ^ 2) := by
        exact mul_le_mul_of_nonneg_right hC_bound hmul
    _ = C * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by ring
end HansonWright
