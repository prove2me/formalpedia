-- Prove2me | solution 2 for AllRLorentzKKTHamming.m8_bar_root_ub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:50:14.929063+00:00
-- url     : https://prove2.me/submissions/dc8b4f0f-d9ef-47c3-b2b9-fa4286639f86

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    0 < (32620 : Int) ^ 4 - 8 * 32620 ^ 2 * 10000 ^ 2 - 8 * 32620 * 10000 ^ 3 - 2 * 10000 ^ 4 := by decide
