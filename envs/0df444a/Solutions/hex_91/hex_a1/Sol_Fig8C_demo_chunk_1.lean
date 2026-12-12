-- Prove2me | solution 1 for Fig8C.demo_chunk_1
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:23.310846+00:00
-- url     : https://prove2.me/submissions/5bd2f314-a008-4102-a200-ceb906006634

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X1 DA1 DB1 DC1 = some (X2, DA2, DB2, DC2) := by decide +kernel
