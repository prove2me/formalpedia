-- Prove2me | solution 1 for AllRLorentzKKTHamming.r3_beats_three_quarters
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:05.752029+00:00
-- url     : https://prove2.me/submissions/05c300d7-5d01-4a5c-b743-cdbf6e082b59

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    4 * (7273 : Int) < 3 * 10000 := by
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
