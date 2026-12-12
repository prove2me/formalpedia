-- Prove2me | solution 1 for Fig8C.cert_chunk_0
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:18:43.984087+00:00
-- url     : https://prove2.me/submissions/07ab4f66-d47b-4574-983c-d5476b217da4

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkNear 40 X0 N0 = some (X1, N1) := by decide +kernel
