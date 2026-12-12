-- Prove2me | solution 2 for RleRelaxationV3.int_mul3_cross
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:03:35.714236+00:00
-- url     : https://prove2.me/submissions/e4e1fbad-2d87-49dd-a7a5-5022ef6c3c18

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a1 a2 b1 b2 c : Int) :
    (a1 * b2 * c) * (a2 * b1 * c) = a1 * a2 * b1 * b2 * (c * c) := by grind
