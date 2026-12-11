-- Prove2me | solution 1 for AllRLorentzKKTHamming.r3_discriminant_negative_at_29_10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:06.775549+00:00
-- url     : https://prove2.me/submissions/f39a5efa-288c-440a-9f64-e800bef8a447

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    -- Scale all coefficients by D = 4 * 100 * 100000 * 10000^2? Easier: common denom 4000000000000 = 4 * 10^12
    -- With s0 = 29/10 (c_tz = 2401/400), p2 = 52448/100000 = 1639/3125, P = 7273/10000:
    -- c_tz * p2 = 2401 * 1639 / (400 * 3125) = 3935239 / 1250000
    -- Let M_den = 1250000 * 10000 = 12500000000; multiply cS, cE, c1 by 1250000 * 10000^2:
    let ctp : Int := 3935239  -- c_tz * p2 * 1250000
    let P : Int := 7273; let Pd : Int := 10000
    -- cS * D0 = (841/100)*D0 - 2*ctp = 841*12500 - 2*3935239 = 2642022
    let cS_sc : Int := 841 * 12500 - 2 * ctp
    -- cE * (D0 * Pd) = 2*P*(-19/10)*D0 - (841/200)*D0*Pd + 2*ctp*P
    --   = -38*P*125000 - 841*6250*Pd + 2*ctp*P
    let cE_sc : Int := -38 * P * 125000 - 841 * 6250 * Pd + 2 * ctp * P
    -- c1 * (D0 * Pd^2) = P*(58*P - 10*Pd)*(D0/10) - ctp*P^2
    let c1_sc : Int := P * (58 * P - 10 * Pd) * 125000 - ctp * P * P
    cE_sc ^ 2 < 4 * cS_sc * c1_sc := by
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
