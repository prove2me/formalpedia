-- Prove2me | solution 2 for RleRelaxationV3.int_mul3_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:03:19.213839+00:00
-- url     : https://prove2.me/submissions/9b1fe93a-ebf3-4bbc-837f-c9101db439af

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a b c : Int) :
    (a * b * c) * (a * b * c) = a * a * (b * b) * (c * c) := by grind
