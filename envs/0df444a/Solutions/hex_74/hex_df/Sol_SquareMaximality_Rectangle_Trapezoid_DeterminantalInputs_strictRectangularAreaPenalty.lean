-- Prove2me | solution 1 for SquareMaximality.Rectangle.Trapezoid.DeterminantalInputs.strictRectangularAreaPenalty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:59:50.369154+00:00
-- url     : https://prove2.me/submissions/90b9c1f9-dafa-4e7e-a34c-f776a3184899

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Theorems.hex_0e.hex_a6.Thm_SquareMaximality_Rectangle_Concrete_Inputs_strictRectangularAreaPenalty
import Theorems.hex_90.hex_cc.Thm_SquareMaximality_Rectangle_Kernel_Inputs_strictRectangularAreaPenalty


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
    StrictRectangularAreaPenalty kernelIntegral :=
  (toKernelInputs d htrap).strictRectangularAreaPenalty
end SquareMaximality.Rectangle.Trapezoid.DeterminantalInputs
