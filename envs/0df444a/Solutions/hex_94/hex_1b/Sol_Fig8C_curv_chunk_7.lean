-- Prove2me | solution 1 for Fig8C.curv_chunk_7
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:11.73947+00:00
-- url     : https://prove2.me/submissions/fd285079-3fd4-4166-b115-32c76c553c18

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X7 = some X8 := by decide +kernel
