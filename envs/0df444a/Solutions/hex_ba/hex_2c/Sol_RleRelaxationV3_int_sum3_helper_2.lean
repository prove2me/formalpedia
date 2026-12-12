-- Prove2me | solution 2 for RleRelaxationV3.int_sum3_helper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:04:36.904074+00:00
-- url     : https://prove2.me/submissions/dac76d62-b041-4c1d-bfd7-8312a501437e

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (n1 d1 n2 d2 n3 d3 : Int)
    (h : ((n1 * d2 + n2 * d1) * d3 + n3 * (d1 * d2)) * 34 = 25 * (d1 * d2 * d3)) :
    34 * (n1 * d2 * d3 + n2 * d1 * d3 + n3 * d1 * d2) = 25 * (d1 * d2 * d3) := by grind
