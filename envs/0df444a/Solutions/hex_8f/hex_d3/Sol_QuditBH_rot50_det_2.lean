-- Prove2me | solution 2 for QuditBH.rot50_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:06:25.569506+00:00
-- url     : https://prove2.me/submissions/61388f53-4d71-44f2-8067-253abc1f0652

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution :
    rot50 0 0 * (rot50 1 1 * rot50 2 2 - rot50 1 2 * rot50 2 1) -
    rot50 0 1 * (rot50 1 0 * rot50 2 2 - rot50 1 2 * rot50 2 0) +
    rot50 0 2 * (rot50 1 0 * rot50 2 1 - rot50 1 1 * rot50 2 0) = 125000 := by
  decide
