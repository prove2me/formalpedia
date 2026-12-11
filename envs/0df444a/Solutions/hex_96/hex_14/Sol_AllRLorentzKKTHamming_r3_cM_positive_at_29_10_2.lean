-- Prove2me | solution 2 for AllRLorentzKKTHamming.r3_cM_positive_at_29_10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:09.362245+00:00
-- url     : https://prove2.me/submissions/7f956a22-65fe-489e-95e7-2deaea1dab6d

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let s0n : Int := 29; let s0d : Int := 10
    let p2n : Int := 52448; let p2d : Int := 100000
    let Pn : Int := 7273; let Pd : Int := 10000
    -- cM = P*(2P-1)*(2*s0+1) - ((s0+2)^2/4)*p2*P^2 > 0
    -- Clear denom: 4 * s0d^2 * p2d * Pd^2
    let lhs : Int := 4 * s0d * p2d * Pn * (2 * Pn - Pd) * (2 * s0n + s0d)
    let rhs : Int := (s0n + 2 * s0d) ^ 2 * p2n * Pn ^ 2
    rhs < lhs := by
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
