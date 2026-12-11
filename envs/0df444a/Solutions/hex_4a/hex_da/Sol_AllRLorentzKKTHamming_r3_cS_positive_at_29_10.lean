-- Prove2me | solution 1 for AllRLorentzKKTHamming.r3_cS_positive_at_29_10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:08.135789+00:00
-- url     : https://prove2.me/submissions/f6276ad5-3566-491d-b7f1-e7e98cbd3433

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let s0n : Int := 29; let s0d : Int := 10
    let p2n : Int := 52448; let p2d : Int := 100000
    (s0n + 2 * s0d) ^ 2 * p2n < 2 * s0n ^ 2 * p2d := by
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
