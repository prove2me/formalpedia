-- Prove2me | solution 1 for Fig8C.demo_chunk_2
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:24.535372+00:00
-- url     : https://prove2.me/submissions/d7327612-36f9-41f5-bfb8-4f1163a43732

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X2 DA2 DB2 DC2 = some (X3, DA3, DB3, DC3) := by decide +kernel
