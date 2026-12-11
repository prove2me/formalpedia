-- Prove2me | solution 2 for AllRLorentzKKTHamming.r3_cS_positive_at_29_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:45:21.1599+00:00
-- url     : https://prove2.me/submissions/7357a2d0-1641-43be-b1f8-a48ad217a30c

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    let s0n : Int := 29; let s0d : Int := 10
    let p2n : Int := 52448; let p2d : Int := 100000
    (s0n + 2 * s0d) ^ 2 * p2n < 2 * s0n ^ 2 * p2d := by decide
