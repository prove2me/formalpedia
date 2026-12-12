-- Prove2me | solution 1 for BesselTuranWronskianV3.cert_bessel_factorial_and_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:18:23.929269+00:00
-- url     : https://prove2.me/submissions/68456d3a-2477-4a6b-85cb-c8ccc0a4cc14

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution :
    (4 * ((2 : Int) ^ 4 - 4 * 1 ^ 4) = 3 * 2 ^ 4) ∧
    (fact 2 * fact 3 ≤ fact 4 ∧ fact 3 * fact 4 ≤ fact 6 ∧ fact 4 * fact 4 ≤ fact 7) ∧
    (4 * fact 5 ≤ fact 6 ∧ 5 * fact 6 ≤ fact 7) := by
  decide
