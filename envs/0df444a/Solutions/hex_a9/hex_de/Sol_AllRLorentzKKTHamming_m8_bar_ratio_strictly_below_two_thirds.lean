-- Prove2me | solution 1 for AllRLorentzKKTHamming.m8_bar_ratio_strictly_below_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:50.203567+00:00
-- url     : https://prove2.me/submissions/425d9d91-d774-4c6b-8e9e-19a116179328

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    3 * (32620 : Int) ^ 2 < 32 * 10000 ^ 2 := by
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
