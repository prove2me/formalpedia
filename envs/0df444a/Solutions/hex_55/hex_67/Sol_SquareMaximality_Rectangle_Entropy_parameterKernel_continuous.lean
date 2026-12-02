-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.parameterKernel_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:06:06.580748+00:00
-- url     : https://prove2.me/submissions/4b3b68c2-96eb-44f0-9eea-4f725f3fbc09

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
    Continuous (Function.uncurry parameterKernel) := by
  unfold parameterKernel Function.uncurry
  have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.2) :=
    Real.continuous_sin.comp continuous_snd
  have harg : Continuous (fun p : ℝ × ℝ =>
      1 + (p.1 * Real.sin p.2) ^ 2) := by fun_prop
  exact hsin.div (Real.continuous_sqrt.comp harg) fun p => by positivity
end SquareMaximality.Rectangle.Entropy
