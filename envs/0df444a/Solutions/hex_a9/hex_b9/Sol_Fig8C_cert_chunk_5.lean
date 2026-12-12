-- Prove2me | solution 1 for Fig8C.cert_chunk_5
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:08.146073+00:00
-- url     : https://prove2.me/submissions/54ac3a0b-4cce-4638-a088-33dc90f727c0

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X5 N5 = some (X6, N6) := by decide +kernel
