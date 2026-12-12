-- Prove2me | solution 1 for Fig8C.curv_chunk_8
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:12.816677+00:00
-- url     : https://prove2.me/submissions/1833832a-1a7c-4aba-909f-fba09330339b

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X8 = some X9 := by decide +kernel
