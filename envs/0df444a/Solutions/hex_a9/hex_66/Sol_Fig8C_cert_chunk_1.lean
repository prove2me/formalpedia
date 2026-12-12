-- Prove2me | solution 1 for Fig8C.cert_chunk_1
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:03.478015+00:00
-- url     : https://prove2.me/submissions/28f0f6f2-0ed5-4a34-8786-0b31a7d8a263

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkNear 40 X1 N1 = some (X2, N2) := by decide +kernel
