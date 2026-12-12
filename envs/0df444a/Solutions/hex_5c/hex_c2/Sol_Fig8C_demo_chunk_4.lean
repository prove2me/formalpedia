-- Prove2me | solution 1 for Fig8C.demo_chunk_4
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:26.933661+00:00
-- url     : https://prove2.me/submissions/6e618bf8-fbd8-414d-98e4-6273c45c6ef5

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X4 DA4 DB4 DC4 = some (X5, DA5, DB5, DC5) := by decide +kernel
