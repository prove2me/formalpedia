-- Prove2me | solution 1 for AllRLorentzKKTHamming.hamming_triangle_free_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:00.872194+00:00
-- url     : https://prove2.me/submissions/b69ba430-874e-4c4b-8b2e-6c73c27b47cd

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution (k w1 w2 w3 : Int)
    (hsum : w1 + w2 + w3 ≤ 2 * k)
    (h1 : 2 * k < 3 * w1) (h2 : 2 * k < 3 * w2) (h3 : 2 * k < 3 * w3) :
    False := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
