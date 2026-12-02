-- Prove2me | solution 1 for UnitaryProducts.Prose.integral_log_chord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:33.61033+00:00
-- url     : https://prove2.me/submissions/4f6bb983-e03d-4659-8c30-84760fdf8d70

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (∫ u : ℝ in (0 : ℝ)..1, (z - 1) / (1 + (u : ℂ) * (z - 1))) = Complex.log z := by
  have hlog := Complex.log_eq_integral (z := z - 1) (by simpa using hz)
  simpa only [add_sub_cancel, div_eq_mul_inv, Complex.real_smul,
    intervalIntegral.integral_const_mul] using hlog.symm
end UnitaryProducts.Prose
