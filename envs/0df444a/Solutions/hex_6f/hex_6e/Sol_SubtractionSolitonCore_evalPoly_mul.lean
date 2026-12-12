-- Prove2me | solution 1 for SubtractionSolitonCore.evalPoly_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:55:33.47155+00:00
-- url     : https://prove2.me/submissions/90250474-1c14-422a-936c-f56b08ad1944

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_10.hex_91.Thm_SubtractionSolitonCore_evalPoly_add
import Theorems.hex_3c.hex_52.Thm_SubtractionSolitonCore_evalPoly_scale

open SubtractionSolitonCore

theorem solution (as bs : List Int) (t : Int) :
    evalPoly (polyMul as bs) t = evalPoly as t * evalPoly bs t := by
  induction as with
  | nil => simp [polyMul, evalPoly]
  | cons a as ih =>
    simp only [polyMul, evalPoly, evalPoly_add, evalPoly_scale, ih, Int.add_mul, Int.zero_add]
    rw [Int.mul_assoc t (evalPoly as t) (evalPoly bs t)]
