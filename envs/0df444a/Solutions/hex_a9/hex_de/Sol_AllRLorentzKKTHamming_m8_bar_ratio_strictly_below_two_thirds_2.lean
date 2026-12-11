-- Prove2me | solution 2 for AllRLorentzKKTHamming.m8_bar_ratio_strictly_below_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:50:31.929116+00:00
-- url     : https://prove2.me/submissions/069ee3c7-1b10-4955-9b12-627c750a9c53

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    3 * (32620 : Int) ^ 2 < 32 * 10000 ^ 2 := by decide
