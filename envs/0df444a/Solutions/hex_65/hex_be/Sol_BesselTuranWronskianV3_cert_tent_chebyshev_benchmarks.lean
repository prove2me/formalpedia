-- Prove2me | solution 1 for BesselTuranWronskianV3.cert_tent_chebyshev_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:18:12.556548+00:00
-- url     : https://prove2.me/submissions/e9179acf-ea2f-4a6e-90b0-d296a1769500

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution :
    (tentCoeff 1 2 1 = 1 ∧ 6 * (tentCoeff 1 2 1 * 1) = 1 * 2 * (4 - 1)) ∧
    (tentCoeff 1 3 2 = 2 ∧ 6 * (tentCoeff 1 3 2 * 2) = 1 * 3 * (9 - 1)) ∧
    (tentCoeff 2 5 1 = 2 ∧ tentCoeff 2 5 3 = 6 ∧ tentCoeff 2 5 5 = 3 ∧
      6 * (2 * 1 + 6 * 3 + 3 * 5) = 2 * 5 * (25 - 4)) ∧
    (tentCoeff 3 6 1 = 3 ∧ tentCoeff 3 6 3 = 9 ∧ tentCoeff 3 6 5 = 6 ∧ tentCoeff 3 6 7 = 3 ∧
      6 * (3 * 1 + 9 * 3 + 6 * 5 + 3 * 7) = 3 * 6 * (36 - 9)) := by
  decide
