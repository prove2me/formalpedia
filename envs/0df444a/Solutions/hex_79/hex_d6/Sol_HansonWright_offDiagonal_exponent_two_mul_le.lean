-- Prove2me | solution 1 for HansonWright.offDiagonal_exponent_two_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:49.687394+00:00
-- url     : https://prove2.me/submissions/0f9bca05-8101-47e5-9f45-5f71860f5797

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
theorem _root_.solution {K C F l : ℝ}
    (hC_offdiag_quad : 64 * exp 1 ^ 2 ≤ C) :
    exp 1 ^ 2 * (4 * (2 * l)) ^ 2 * K ^ 4 * F ^ 2 ≤
      C * l ^ 2 * K ^ 4 * F ^ 2 := by
  have hnonneg : 0 ≤ l ^ 2 * K ^ 4 * F ^ 2 := by positivity
  calc
    exp 1 ^ 2 * (4 * (2 * l)) ^ 2 * K ^ 4 * F ^ 2
        = (64 * exp 1 ^ 2) * (l ^ 2 * K ^ 4 * F ^ 2) := by ring
    _ ≤ C * (l ^ 2 * K ^ 4 * F ^ 2) :=
      mul_le_mul_of_nonneg_right hC_offdiag_quad hnonneg
    _ = C * l ^ 2 * K ^ 4 * F ^ 2 := by ring
end HansonWright
