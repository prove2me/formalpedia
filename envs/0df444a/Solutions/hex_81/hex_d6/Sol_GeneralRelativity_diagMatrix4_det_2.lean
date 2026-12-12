-- Prove2me | solution 2 for GeneralRelativity.diagMatrix4_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:55:59.364246+00:00
-- url     : https://prove2.me/submissions/1dac0bbc-8c4b-4ff0-97f6-85cf032d4b60

import Mathlib
import Definitions.hex_01.hex_05.Def_GeometricThermodynamicsRegimeB

open GeneralRelativity

theorem solution (d0 d1 d2 d3 : Real) :
    (diagMatrix4 d0 d1 d2 d3).det = d0 * d1 * d2 * d3 := by
  simp [diagMatrix4, Matrix.det_diagonal, Fin.prod_univ_succ, mul_assoc]
