-- Prove2me | solution 1 for Fig8C.cert_point_3
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:15.028103+00:00
-- url     : https://prove2.me/submissions/58f386e9-e832-4420-a77d-dad3fa461e79

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd (fun _ => true) 100 Ppt1 = some Ph2 := by decide +kernel
