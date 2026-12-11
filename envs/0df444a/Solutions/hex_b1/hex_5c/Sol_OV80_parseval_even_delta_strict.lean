-- Prove2me | solution 1 for OV80.parseval_even_delta_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:20:59.581435+00:00
-- url     : https://prove2.me/submissions/1fa2a9bf-79df-4079-aeef-9fef87db1c35

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (m : Nat) (hm : m ≥ 2) :
    2 ^ (2 * m - 2) + 2 ^ m + 1 < 2 ^ (2 * m) := by
  have h1 : 2 ^ (2 * m) = 4 * 2 ^ (2 * m - 2) := by
    have hidx : 2 * m = (2 * m - 2) + 2 := by omega
    have hp : 2 ^ ((2 * m - 2) + 2) = 2 ^ (2 * m - 2) * 2 ^ 2 := Nat.pow_add 2 (2 * m - 2) 2
    rw [← hidx] at hp
    omega
  have h2 : 2 ^ m ≤ 2 ^ (2 * m - 2) :=
    Nat.le_of_dvd (Nat.two_pow_pos (2 * m - 2)) (Nat.pow_dvd_pow 2 (by omega))
  have h3 : 2 ^ 2 ≤ 2 ^ (2 * m - 2) :=
    Nat.le_of_dvd (Nat.two_pow_pos (2 * m - 2)) (Nat.pow_dvd_pow 2 (by omega))
  omega
