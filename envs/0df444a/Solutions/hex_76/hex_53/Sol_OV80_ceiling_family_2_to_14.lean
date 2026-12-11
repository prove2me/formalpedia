-- Prove2me | solution 1 for OV80.ceiling_family_2_to_14
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:21:50.113803+00:00
-- url     : https://prove2.me/submissions/fca028e7-22f4-4027-b52d-7cff27f8cb16

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution :
    (List.range 13).all (fun i => checkCeilingFamily (i + 2)) = true := by
  decide
