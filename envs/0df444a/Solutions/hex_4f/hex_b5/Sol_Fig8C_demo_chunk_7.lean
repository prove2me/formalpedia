-- Prove2me | solution 1 for Fig8C.demo_chunk_7
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:30.226716+00:00
-- url     : https://prove2.me/submissions/9429de4d-de70-4fd9-a0b6-c0f405e348ca

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X7 DA7 DB7 DC7 = some (X8, DA8, DB8, DC8) := by decide +kernel
