-- Prove2me | solution 1 for TapeMulV2.mersenne_coprime_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:03:50.818641+00:00
-- url     : https://prove2.me/submissions/f20eb043-e9c2-457b-8327-9268cfe10f48

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_e5.hex_1e.Thm_TapeMulV2_mersenne_gcd

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution {a b : Nat} (h : Nat.gcd a b = 1) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 1 := by
  simp [mersenne_gcd, h]
