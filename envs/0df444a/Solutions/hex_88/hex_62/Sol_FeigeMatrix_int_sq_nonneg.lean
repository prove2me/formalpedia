-- Prove2me | solution 1 for FeigeMatrix.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:24:28.226368+00:00
-- url     : https://prove2.me/submissions/75f7dd50-3a6c-441a-bbeb-73465eabb885

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (z : Int) : 0 <= z * z := by
  by_cases h : 0 <= z
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -z := by omega
    have hm : 0 <= (-z) * (-z) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hm
