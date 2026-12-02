-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.rationalKernel_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:06:07.799148+00:00
-- url     : https://prove2.me/submissions/96e2a4a1-619a-4612-9549-6fff9ac21be0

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
theorem _root_.solution :
    Continuous (Function.uncurry rationalKernel) := by
  unfold rationalKernel Function.uncurry
  have hden : Continuous (fun p : ℝ × ℝ => 1 + (p.1 * p.2) ^ 2) := by
    fun_prop
  exact continuous_const.div hden fun p => by positivity
end SquareMaximality.Rectangle.Entropy
