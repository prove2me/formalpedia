-- Prove2me | solution 2 for Width3Beyond3Tenths.thm42_bernstein_basis_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:31:42.44204+00:00
-- url     : https://prove2.me/submissions/3b188126-e7a9-41a8-9bb5-1cf6bcaf773e

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution
    (S t : Int) (ht0 : 0 ≤ t) (htS : t ≤ S) (j k : Nat) :
    0 ≤ (t ^ j) * ((S - t) ^ k) :=
  Int.mul_nonneg (Int.pow_nonneg ht0) (Int.pow_nonneg (by omega))
