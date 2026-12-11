-- Prove2me | solution 1 for AllRLorentzKKTHamming.m8_bar_root_lb
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:52.377905+00:00
-- url     : https://prove2.me/submissions/f40f2890-d24b-4fd4-85b6-d8a42671b5a1

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    (32619 : Int) ^ 4 - 8 * 32619 ^ 2 * 10000 ^ 2 - 8 * 32619 * 10000 ^ 3 - 2 * 10000 ^ 4 < 0 := by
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
