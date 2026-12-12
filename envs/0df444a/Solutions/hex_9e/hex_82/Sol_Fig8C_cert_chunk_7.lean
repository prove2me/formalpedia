-- Prove2me | solution 1 for Fig8C.cert_chunk_7
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:10.368739+00:00
-- url     : https://prove2.me/submissions/753ed11c-9b22-4458-8d46-ed024956d795

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X7 N7 = some (X8, N8) := by decide +kernel
