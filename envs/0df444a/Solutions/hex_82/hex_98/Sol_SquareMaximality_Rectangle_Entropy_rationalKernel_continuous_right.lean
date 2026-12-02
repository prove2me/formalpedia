-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.rationalKernel_continuous_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:12.096957+00:00
-- url     : https://prove2.me/submissions/d2266811-5be3-4d3f-a183-5e2679408952

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution (u : ℝ) :
    Continuous (rationalKernel u) := by
  unfold rationalKernel
  have hden : Continuous (fun v : ℝ => 1 + (u * v) ^ 2) := by fun_prop
  exact continuous_const.div hden fun v => by positivity
end SquareMaximality.Rectangle.Entropy
