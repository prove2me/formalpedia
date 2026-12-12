-- Prove2me | solution 1 for HarmonicFrameUncertainty.fejer_C0_certified_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:47:24.691098+00:00
-- url     : https://prove2.me/submissions/6a57e5a3-6094-4e54-a84a-917ef6bedf37

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution :
    let D : Int := 10000000
    let pL : Int := 31415926
    let pU : Int := 31415927
    let tL : Int := 2220309
    let tU : Int := 2220310
    let lL : Int := 4515826
    let lU : Int := 4515829
    -- (a) Rational bracket for t = (pi - 2)/(pi + 2)
    (tL * (pL + 2 * D) ≤ D * (pL - 2 * D)) ∧
    (D * (pU - 2 * D) ≤ tU * (pU + 2 * D)) ∧
    -- (b) 5-term odd-power Taylor lower bound for ln(pi/2) > lL/D
    (lL * (315 * D ^ 8) <
      2 * (315 * tL * D ^ 8 + 105 * tL ^ 3 * D ^ 6 + 63 * tL ^ 5 * D ^ 4 +
           45 * tL ^ 7 * D ^ 2 + 35 * tL ^ 9)) ∧
    -- (c) 5-term odd-power Taylor upper bound + geometric tail (< tU^11) for ln(pi/2) < lU/D
    (2 * (315 * tU * D ^ 10 + 105 * tU ^ 3 * D ^ 8 + 63 * tU ^ 5 * D ^ 6 +
          45 * tU ^ 7 * D ^ 4 + 35 * tU ^ 9 * D ^ 2) + 315 * tU ^ 11 <
      lU * (315 * D ^ 10)) ∧
    -- (d) Monotone lower bound: C_0 > 303830/100000
    (303830 * (pU * pU * (12 * D * D - pL * pL)) <
      100000 * ((2 * D + 4 * lL) * pU * (12 * D * D - pL * pL) +
                2 * D * D * (12 * D * D - pL * pL) +
                (pL * pL + D * D) * pU * D)) ∧
    -- (e) Monotone upper bound: C_0 < 303832/100000
    (100000 * ((2 * D + 4 * lU) * pL * (12 * D * D - pU * pU) +
               2 * D * D * (12 * D * D - pU * pU) +
               (pU * pU + D * D) * pL * D) <
      303832 * (pL * pL * (12 * D * D - pU * pU))) ∧
    -- (f) Headline bracket 3038/1000 < 303830/100000 < 303832/100000 < 3039/1000
    (3038 * 100 < 303830 ∧ 303832 < 3039 * 100) := by
  decide
