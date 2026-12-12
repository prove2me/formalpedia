-- Prove2me | solution 1 for Fig8C.curv_chunk_9
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:13.785494+00:00
-- url     : https://prove2.me/submissions/129a107c-1dab-475d-9c71-a6f690844b24

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X9 = some X10 := by decide +kernel
