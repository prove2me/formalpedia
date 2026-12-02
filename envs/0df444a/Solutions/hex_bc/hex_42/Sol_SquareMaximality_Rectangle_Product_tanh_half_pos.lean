-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.tanh_half_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:01:57.649487+00:00
-- url     : https://prove2.me/submissions/3d412c7c-6e02-44c3-b606-15e67e03bdee

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {z : ℝ} (hz : 0 < z) :
    0 < Real.tanh (z / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
end SquareMaximality.Rectangle.Product
