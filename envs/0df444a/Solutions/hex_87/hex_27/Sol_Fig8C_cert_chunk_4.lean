-- Prove2me | solution 1 for Fig8C.cert_chunk_4
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:06.968455+00:00
-- url     : https://prove2.me/submissions/bfdbeb9f-37d1-41ca-84cb-29177cadaba0

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X4 N4 = some (X5, N5) := by decide +kernel
