-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.coprime_div_gcd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:53:49.620529+00:00
-- url     : https://prove2.me/submissions/10b85553-e54a-492d-a394-0006a1669d6e

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution {a b : Nat} (hg : Nat.gcd a b > 0) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  have hmul : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = Nat.gcd a b * 1 := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right a b), Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hg hmul
