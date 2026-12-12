-- Prove2me | solution 1 for Fig8C.cert_chunk_3
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:05.801661+00:00
-- url     : https://prove2.me/submissions/d8eecd58-9934-47b9-ba73-b01f0efe0bc2

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X3 N3 = some (X4, N4) := by decide +kernel
