-- Prove2me | solution 1 for Fig8C.curv_chunk_2
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:06.204852+00:00
-- url     : https://prove2.me/submissions/42119082-fdf3-441d-bc1b-2bd334cea5a9

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X2 = some X3 := by decide +kernel
