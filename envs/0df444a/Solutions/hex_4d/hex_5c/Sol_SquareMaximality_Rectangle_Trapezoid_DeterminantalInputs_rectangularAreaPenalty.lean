-- Prove2me | solution 1 for SquareMaximality.Rectangle.Trapezoid.DeterminantalInputs.rectangularAreaPenalty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:59:52.595786+00:00
-- url     : https://prove2.me/submissions/687e3f8a-e32c-4fe0-8927-1bd3f3ffefa9

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Theorems.hex_32.hex_84.Thm_SquareMaximality_Rectangle_Concrete_Inputs_rectangularAreaPenalty
import Theorems.hex_6e.hex_71.Thm_SquareMaximality_Rectangle_Kernel_Inputs_rectangularAreaPenalty


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Trapezoid
open Set
open scoped Interval
open MeasureTheory
open Concrete Kernel
open SquareMaximality.Rectangle.Trapezoid.DeterminantalInputs
variable (d : DeterminantalInputs)
include d
namespace SquareMaximality.Rectangle.Trapezoid.DeterminantalInputs
theorem _root_.solution (htrap : SharpTrapezoidFormula) :
    RectangularAreaPenalty kernelIntegral :=
  (toKernelInputs d htrap).rectangularAreaPenalty
end SquareMaximality.Rectangle.Trapezoid.DeterminantalInputs
