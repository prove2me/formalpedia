-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.rectangularSpectralProduct_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:06:08.402784+00:00
-- url     : https://prove2.me/submissions/166169f3-9a2b-4074-8ade-231995abd9f5

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_33.hex_ef.Thm_SquareMaximality_Rectangle_Product_eigenRowProduct_pos

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    0 < rectangularSpectralProduct a t := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  apply mul_pos (inv_pos.mpr haR)
  exact Finset.prod_pos fun j hj => eigenRowProduct_pos ha ht hj
end SquareMaximality.Rectangle.Product
