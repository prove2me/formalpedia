-- Prove2me | solution 1 for Immanant2QuotientRG.r2_ab_quadratic_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:13:19.354404+00:00
-- url     : https://prove2.me/submissions/766af306-4613-4653-8020-f4786604c949

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (a b : Int) :
    a * (a - 1) + b * (b - 1) - 2 * (a * b) = (a - b) * (a - b) - (a + b) := by
  rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega
