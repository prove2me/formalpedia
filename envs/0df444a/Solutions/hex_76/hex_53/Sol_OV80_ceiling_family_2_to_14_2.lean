-- Prove2me | solution 2 for OV80.ceiling_family_2_to_14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:21:56.352141+00:00
-- url     : https://prove2.me/submissions/11744879-e299-4bd8-bef7-dbc4d6936434

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80
theorem solution :
    (List.range 13).all (fun i => checkCeilingFamily (i + 2)) = true := by
  decide +kernel
