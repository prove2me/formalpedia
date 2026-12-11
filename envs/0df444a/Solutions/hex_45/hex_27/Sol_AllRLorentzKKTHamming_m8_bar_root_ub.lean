-- Prove2me | solution 1 for AllRLorentzKKTHamming.m8_bar_root_ub
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:51.382278+00:00
-- url     : https://prove2.me/submissions/4ec9b7e0-e868-4871-ad9e-27613c51ba24

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    0 < (32620 : Int) ^ 4 - 8 * 32620 ^ 2 * 10000 ^ 2 - 8 * 32620 * 10000 ^ 3 - 2 * 10000 ^ 4 := by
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
