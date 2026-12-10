-- Prove2me | solution 1 for YMThetaVacuum.kurtosis_endpoint_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:07:46.799644+00:00
-- url     : https://prove2.me/submissions/5b012279-28d6-4f9b-bf2c-56dba40a960c

import Definitions.hex_c9.hex_4e.Def_ThetaVacuumCerts_8SHBBM

open YMThetaVacuum

theorem solution (N : Nat) (hN : 2 <= N) :
    12 < 12 * (N * N) := by
  have h4 : 4 <= N * N := Nat.mul_le_mul hN hN
  have h48 : 48 <= 12 * (N * N) := Nat.mul_le_mul_left 12 h4
  exact Nat.lt_of_lt_of_le (by decide) h48
