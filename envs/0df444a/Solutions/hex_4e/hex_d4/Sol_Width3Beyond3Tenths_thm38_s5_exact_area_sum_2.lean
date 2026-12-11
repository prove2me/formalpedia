-- Prove2me | solution 2 for Width3Beyond3Tenths.thm38_s5_exact_area_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:30:46.845374+00:00
-- url     : https://prove2.me/submissions/dce99db0-33cb-4d0c-8f38-9bdeaf4affab

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution : sumArea64 (qtreeLeaves s5Tree) = 4096 := by decide
