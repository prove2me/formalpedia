-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.integral_parameterKernel_sin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:52.574634+00:00
-- url     : https://prove2.me/submissions/69d68997-5c11-44a1-97d7-2ad556bf2332

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_33.hex_aa.Thm_SquareMaximality_Rectangle_Entropy_integral_parameterKernel

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution (θ : ℝ) :
    (∫ u in (0 : ℝ)..1, parameterKernel u θ) = Real.arsinh (Real.sin θ) := by
  exact integral_parameterKernel (Real.sin θ)
end SquareMaximality.Rectangle.Entropy
