-- Prove2me | solution 1 for YMThetaVacuum.semiclassical_gap_all_n_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:07:30.245105+00:00
-- url     : https://prove2.me/submissions/59bd3f3e-129e-494c-80e9-e83197f9b23c

import Definitions.hex_c9.hex_4e.Def_ThetaVacuumCerts_8SHBBM

open YMThetaVacuum

theorem solution (N : Nat) (hN : 3 <= N) :
    10 < 4 * N := by
  have h12 : 12 <= 4 * N := Nat.mul_le_mul_left 4 hN
  exact Nat.lt_of_lt_of_le (by decide) h12
