-- Prove2me | solution 1 for OV80.v2_add_of_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:19:53.070241+00:00
-- url     : https://prove2.me/submissions/1ae26bda-b929-4aeb-88bf-cafd3a228545

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_b4.hex_5e.Thm_OV80_lt_of_pow2_lt
import Theorems.hex_5c.hex_8d.Thm_OV80_not_pow_v2_succ_dvd
import Theorems.hex_ed.hex_14.Thm_OV80_pow_v2_dvd
import Theorems.hex_86.hex_3a.Thm_OV80_pow_v2_le
import Theorems.hex_d0.hex_43.Thm_OV80_v2_eq_of_dvd_and_not_dvd

open OV80

theorem solution (a d e : Nat) (hd : d > 0) (hdlt : d < 2 ^ e) (hdvd : 2 ^ e ∣ a) :
    v2 (a + d) = v2 d := by
  have hvlt : v2 d < e := by
    have h1 : 2 ^ v2 d ≤ d := pow_v2_le d hd
    have h2 : 2 ^ v2 d < 2 ^ e := Nat.lt_of_le_of_lt h1 hdlt
    exact lt_of_pow2_lt h2
  apply v2_eq_of_dvd_and_not_dvd (a + d) (v2 d) (by omega)
  · have ha : 2 ^ v2 d ∣ a := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
    exact Nat.dvd_add ha (pow_v2_dvd d hd)
  · intro hsum
    have ha : 2 ^ (v2 d + 1) ∣ a := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
    have hd' : 2 ^ (v2 d + 1) ∣ d := (Nat.dvd_add_right ha).mp hsum
    exact not_pow_v2_succ_dvd d hd hd'
