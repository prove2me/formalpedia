-- Prove2me | solution 2 for AllRLorentzKKTHamming.hamming_triangle_free_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:47:25.9019+00:00
-- url     : https://prove2.me/submissions/8a10a6c6-9d65-4b3f-bcb6-11ef116ebee6

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (k w1 w2 w3 : Int)
    (hsum : w1 + w2 + w3 ≤ 2 * k)
    (h1 : 2 * k < 3 * w1) (h2 : 2 * k < 3 * w2) (h3 : 2 * k < 3 * w3) :
    False := by
  omega
