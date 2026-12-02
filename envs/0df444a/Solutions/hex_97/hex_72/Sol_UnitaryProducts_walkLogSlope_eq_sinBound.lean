-- Prove2me | solution 1 for UnitaryProducts.walkLogSlope_eq_sinBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:53.059126+00:00
-- url     : https://prove2.me/submissions/3da44ca6-e7b5-4119-9a60-103a31b574f3

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
public import Theorems.hex_d5.hex_59.Thm_UnitaryProducts_Corrector_frameMult_sub_half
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
namespace UnitaryProducts
theorem _root_.solution {w : ℝ} (hw0 : 0 < w) (hw : w < 2 * π) :
    walkLogSlope w = sinBound w := by
  have ha : |w| < 2 * π := by rwa [abs_of_pos hw0]
  have hah : |w / 2| < 2 * π := by rw [abs_of_pos (half_pos hw0)]; linarith
  have hfw : frameBound w = frameMult w := by
    simpa only [abs_of_pos hw0] using frameBound_abs_eq_frameMult ha
  have hfwh : frameBound (w / 2) = frameMult (w / 2) := by
    simpa only [abs_of_pos (half_pos hw0)] using frameBound_abs_eq_frameMult hah
  rw [walkLogSlope, hfw, hfwh, frameMult_sub_half hw0 hw, sinBound]
  have hs := (Real.sin_pos_of_pos_of_lt_pi (half_pos hw0) (by linarith : w / 2 < π)).ne'
  field_simp; ring
end UnitaryProducts
