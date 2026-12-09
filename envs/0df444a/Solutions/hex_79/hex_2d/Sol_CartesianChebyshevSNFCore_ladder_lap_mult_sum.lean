-- Prove2me | solution 1 for CartesianChebyshevSNFCore.ladder_lap_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:37:01.637738+00:00
-- url     : https://prove2.me/submissions/0b9e391e-dc3d-4d04-b12b-4ec35e4bdb58

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a m : Nat) (ha : 2 <= a) (hm : 1 <= m) :
    (m - 1) * a + 1 + (a - 2) + 1 = m * a := by
  have h1 : m = (m - 1) + 1 := by omega
  conv => rhs; rw [h1]
  rw [Nat.add_mul, Nat.one_mul]
  omega
