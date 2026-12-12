-- Prove2me | solution 1 for Fig8C.curv_chunk_5
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:09.515535+00:00
-- url     : https://prove2.me/submissions/08b22e7e-6ac0-4690-a483-78d8f3da371a

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X5 = some X6 := by decide +kernel
