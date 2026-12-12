-- Prove2me | solution 1 for GeneralRelativity.diagMatrix4_det
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-11T22:55:47.683005+00:00
-- url     : https://prove2.me/submissions/bce0a52f-0c96-4879-936d-a5b651b439f6

import Mathlib
import Definitions.hex_01.hex_05.Def_GeometricThermodynamicsRegimeB

open GeneralRelativity in
theorem _root_.solution (d0 d1 d2 d3 : Real) :
    (diagMatrix4 d0 d1 d2 d3).det = d0 * d1 * d2 * d3 := by
  simp [diagMatrix4, Matrix.det_diagonal, Fin.prod_univ_four]
