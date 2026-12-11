-- Prove2me | solution 1 for KilledVonMisesBridge.tail_ratio_M_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:10:20.215152+00:00
-- url     : https://prove2.me/submissions/b1f9f4b9-1ef5-4de4-944b-33ea341e2a57

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (M : Int) (hM : 1 ≤ M) :
    (M + 1) * (M + 1) * (M + 1) * (M + 1) < M * (M + 2) * (M + 2) * (M + 2) := by
  have hdiff : M * (M + 2) * (M + 2) * (M + 2) - (M + 1) * (M + 1) * (M + 1) * (M + 1) =
      2 * (M * M * M) + 6 * (M * M) + 4 * M - 1 := by grind
  have h1 : 1 ≤ M * M := by
    have : 0 ≤ (M - 1) * (M + 1) := Int.mul_nonneg (by omega) (by omega)
    grind
  have h2 : 1 ≤ M * M * M := by
    have : 0 ≤ (M - 1) * (M * M) := Int.mul_nonneg (by omega) (by omega)
    grind
  omega
