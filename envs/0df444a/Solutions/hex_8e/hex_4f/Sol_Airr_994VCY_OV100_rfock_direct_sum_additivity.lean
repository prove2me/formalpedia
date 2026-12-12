-- Prove2me | solution 1 for Airr_994VCY.OV100.rfock_direct_sum_additivity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T14:26:52.165646+00:00
-- url     : https://prove2.me/submissions/5362baf8-a6c2-46e8-aae0-a56d643f6163

import Mathlib.Tactic.Ring

theorem solution (nA nB PA PB SA SB : Int) :
    (nA + nB) * (PA * PB) - (SA * PB + PA * SB) =
    (nA * PA - SA) * PB + PA * (nB * PB - SB) := by ring
