-- Prove2me | solution 1 for Fig8C.curv_chunk_6
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:10.673567+00:00
-- url     : https://prove2.me/submissions/cfbe0806-165d-402b-9244-d111303bb943

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X6 = some X7 := by decide +kernel
