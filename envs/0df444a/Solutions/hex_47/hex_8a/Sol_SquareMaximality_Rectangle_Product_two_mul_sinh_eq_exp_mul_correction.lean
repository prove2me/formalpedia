-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.two_mul_sinh_eq_exp_mul_correction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:02:13.89883+00:00
-- url     : https://prove2.me/submissions/d7d2d802-a90f-4520-8009-8d6b16104bb2

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution (z : ℝ) :
    2 * Real.sinh z = Real.exp z * (1 - Real.exp (-2 * z)) := by
  rw [Real.sinh_eq]
  have he2 : Real.exp z * Real.exp (-2 * z) = Real.exp (-z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_sub, mul_one, he2]
  ring
end SquareMaximality.Rectangle.Product
