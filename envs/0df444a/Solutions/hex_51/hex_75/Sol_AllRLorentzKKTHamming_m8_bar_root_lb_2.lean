-- Prove2me | solution 2 for AllRLorentzKKTHamming.m8_bar_root_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:49:58.068098+00:00
-- url     : https://prove2.me/submissions/a9a69fa5-bac8-4bf7-9ace-e589e531579d

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    (32619 : Int) ^ 4 - 8 * 32619 ^ 2 * 10000 ^ 2 - 8 * 32619 * 10000 ^ 3 - 2 * 10000 ^ 4 < 0 := by decide
