-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t05_coprime_pairs_concrete
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:11:24.600994+00:00
-- url     : https://prove2.me/submissions/af6197f8-7421-4a52-820e-85e177d1507c

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution :
    Nat.gcd 4 3 = 1 ∧ Nat.gcd 16 7 = 1 ∧
    Nat.gcd 5 4 = 1 ∧ Nat.gcd 25 9 = 1 ∧
    Nat.gcd 6 5 = 1 ∧ Nat.gcd 36 11 = 1 ∧
    Nat.gcd 8 7 = 1 ∧ Nat.gcd 64 15 = 1 := by decide
