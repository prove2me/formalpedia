-- Prove2me | solution 1 for OV80.v2_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:19:41.745525+00:00
-- url     : https://prove2.me/submissions/3b819932-57a5-4dd2-8667-4819282b65d3

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_d0.hex_43.Thm_OV80_v2_eq_of_dvd_and_not_dvd

open OV80

theorem solution (k : Nat) : v2 (2 ^ k) = k := by
  apply v2_eq_of_dvd_and_not_dvd (2 ^ k) k (Nat.two_pow_pos k) (Nat.dvd_refl _)
  intro h
  have hle := Nat.le_of_dvd (Nat.two_pow_pos k) h
  have hlt : 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos k
    omega
  omega
