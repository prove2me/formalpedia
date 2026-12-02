-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.arsinhSinIntegral_eq_catalanConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:10:05.639051+00:00
-- url     : https://prove2.me/submissions/f317bc06-07c1-49a9-ab3c-b0d7804bcfe4

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_b6.hex_af.Thm_SquareMaximality_Rectangle_Entropy_arsinhSinIntegral_eq_parameterDouble
import Theorems.hex_e4.hex_84.Thm_SquareMaximality_Rectangle_Entropy_integral_parameterKernel_eq_rationalKernel
import Theorems.hex_c6.hex_a8.Thm_SquareMaximality_Rectangle_Entropy_rationalDoubleIntegral_eq_catalanConstant

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.arsinh (Real.sin θ)) =
      catalanConstant := by
  rw [arsinhSinIntegral_eq_parameterDouble]
  calc
    (∫ u in (0 : ℝ)..1,
        ∫ θ in (0 : ℝ)..Real.pi / 2, parameterKernel u θ) =
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, rationalKernel u v := by
      apply intervalIntegral.integral_congr
      intro u _hu
      exact integral_parameterKernel_eq_rationalKernel u
    _ = catalanConstant := rationalDoubleIntegral_eq_catalanConstant
end SquareMaximality.Rectangle.Entropy
