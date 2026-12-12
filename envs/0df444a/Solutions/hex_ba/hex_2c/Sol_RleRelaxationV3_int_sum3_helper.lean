-- Prove2me | solution 1 for RleRelaxationV3.int_sum3_helper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:58:56.431717+00:00
-- url     : https://prove2.me/submissions/5fb39abc-f956-405f-9f4b-df83fb16f27e

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (n1 d1 n2 d2 n3 d3 : Int)
    (h : ((n1 * d2 + n2 * d1) * d3 + n3 * (d1 * d2)) * 34 = 25 * (d1 * d2 * d3)) :
    34 * (n1 * d2 * d3 + n2 * d1 * d3 + n3 * d1 * d2) = 25 * (d1 * d2 * d3) := by
  grind
