-- Prove2me | solution 1 for InnerProductsGeometry.law_of_cosines
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T05:17:52.425587+00:00
-- url     : https://prove2.me/submissions/64e4ab9a-aac7-4bfc-a210-521d60557182

import Mathlib

theorem solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  exact norm_sub_sq_real x y

#print axioms solution
