-- Prove2me | solution 1 for PlancherelHookResolventSharp.bufetov_extinction_partial_fraction_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:11:59.560222+00:00
-- url     : https://prove2.me/submissions/cb3ca5bc-7ddb-486a-a69e-025de3473224

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (h a : Int) :
    4 * h^2 * (a^2 - 1) = a^2 * (4 * h^2 - 1) - (4 * h^2 - a^2) := by
  have h1 : 4 * h^2 * (a^2 - 1) = 4 * h^2 * a^2 - 4 * h^2 := by
    rw [Int.mul_sub, Int.mul_one]
  have h2 : a^2 * (4 * h^2 - 1) = a^2 * (4 * h^2) - a^2 := by
    rw [Int.mul_sub, Int.mul_one]
  have h3 : 4 * h^2 * a^2 = a^2 * (4 * h^2) := Int.mul_comm _ _
  omega
