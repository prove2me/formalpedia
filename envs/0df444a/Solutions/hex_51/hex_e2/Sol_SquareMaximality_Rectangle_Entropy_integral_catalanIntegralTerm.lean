-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.integral_catalanIntegralTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:14.30819+00:00
-- url     : https://prove2.me/submissions/6a44ed59-aec4-4197-8784-1ed48c76ff90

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
theorem _root_.solution (n : ℕ) :
    (∫ u in (0 : ℝ)..1, catalanIntegralTerm n u) =
      (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
  change (∫ u in (0 : ℝ)..1,
    (-1 : ℝ) ^ n * u ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)) = _
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num [Nat.cast_add, Nat.cast_mul]
  field_simp
end SquareMaximality.Rectangle.Entropy
