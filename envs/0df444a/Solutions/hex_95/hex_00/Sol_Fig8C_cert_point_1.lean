-- Prove2me | solution 1 for Fig8C.cert_point_1
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:18:44.98229+00:00
-- url     : https://prove2.me/submissions/a0c9b4a7-a8df-4209-b47d-87f72b442e1d

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd (fun _ => true) 100 Xpt = some Ph1 := by decide +kernel
