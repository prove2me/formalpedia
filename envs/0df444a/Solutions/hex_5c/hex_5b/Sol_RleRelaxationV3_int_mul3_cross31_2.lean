-- Prove2me | solution 2 for RleRelaxationV3.int_mul3_cross31
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:04:09.012996+00:00
-- url     : https://prove2.me/submissions/d9204fc7-b561-4d46-94e5-9c9dc5738b9a

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a3 a1 d1 d2 d3 : Int) :
    (a3 * d1 * d2) * (a1 * d2 * d3) = a3 * a1 * d3 * d1 * (d2 * d2) := by grind
