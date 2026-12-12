-- Prove2me | solution 1 for Immanant2QuotientRG.w4_b2_newton_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:15:17.670454+00:00
-- url     : https://prove2.me/submissions/1efd892c-d4bc-41b9-84ea-0e4b05734c60

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (A4 A2 : Int) (h4 : 0 < A4) (h2 : 0 < A2) :
    (0 : Int) * 0 < 8 * A4 * A2 := by
  have h1 : 0 < A4 * A2 := Int.mul_pos h4 h2
  rw [Int.mul_assoc]
  omega
