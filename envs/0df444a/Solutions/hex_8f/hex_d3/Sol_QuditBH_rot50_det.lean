-- Prove2me | solution 1 for QuditBH.rot50_det
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:21.069677+00:00
-- url     : https://prove2.me/submissions/fb5e1014-920f-4da9-b63d-4f61fcc92049

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    rot50 0 0 * (rot50 1 1 * rot50 2 2 - rot50 1 2 * rot50 2 1) -
    rot50 0 1 * (rot50 1 0 * rot50 2 2 - rot50 1 2 * rot50 2 0) +
    rot50 0 2 * (rot50 1 0 * rot50 2 1 - rot50 1 1 * rot50 2 0) = 125000 := by
  decide +kernel
