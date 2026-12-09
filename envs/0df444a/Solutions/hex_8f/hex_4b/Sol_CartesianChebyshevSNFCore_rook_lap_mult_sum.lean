-- Prove2me | solution 1 for CartesianChebyshevSNFCore.rook_lap_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:36:44.833478+00:00
-- url     : https://prove2.me/submissions/0ef22f36-3388-4391-a1b7-12aa9dd3119e

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    a + a * (b - 2) + 1 + (a - 2) + 1 = a * b := by
  have h1 : b = (b - 2) + 2 := by omega
  conv => rhs; rw [h1]
  rw [Nat.mul_add]
  omega
