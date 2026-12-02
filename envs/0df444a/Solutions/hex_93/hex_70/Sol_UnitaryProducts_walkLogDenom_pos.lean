-- Prove2me | solution 1 for UnitaryProducts.walkLogDenom_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:00.792139+00:00
-- url     : https://prove2.me/submissions/a285db4b-8c8d-41f9-99d5-474f25bf8a4c

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts
theorem _root_.solution {c t : ℝ} (hc0 : -1 < c) (hc1 : c ≤ 1) :
    0 < 1 - 2 * t * (1 - t) * (1 - c) := by
  linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hc1) two_pos.le) (sq_nonneg (2 * t - 1))]
end UnitaryProducts
