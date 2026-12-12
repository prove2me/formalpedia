-- Prove2me | solution 2 for RleRelaxationV3.int_cancel3_helper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:04:25.629518+00:00
-- url     : https://prove2.me/submissions/9a7cfaed-5924-4981-8351-a817a865aeab

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (n d b c : Int) (h : 102 * (n * b * c) = 25 * (d * b * c)) :
    (102 * n - 25 * d) * (b * c) = 0 := by grind
