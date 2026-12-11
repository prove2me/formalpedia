-- Prove2me | solution 1 for OV80.v2_two_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:20:10.003223+00:00
-- url     : https://prove2.me/submissions/7b335e34-89f0-4832-a39b-69946cb8af5c

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_b4.hex_5e.Thm_OV80_lt_of_pow2_lt
import Theorems.hex_5c.hex_8d.Thm_OV80_not_pow_v2_succ_dvd
import Theorems.hex_ed.hex_14.Thm_OV80_pow_v2_dvd
import Theorems.hex_86.hex_3a.Thm_OV80_pow_v2_le
import Theorems.hex_d0.hex_43.Thm_OV80_v2_eq_of_dvd_and_not_dvd

open OV80

theorem solution (k d : Nat) (hd : d > 0) (hdlt : d < 2 ^ k) :
    v2 (2 ^ k - d) = v2 d := by
  have hvlt : v2 d < k := by
    have h1 : 2 ^ v2 d ≤ d := pow_v2_le d hd
    have h2 : 2 ^ v2 d < 2 ^ k := Nat.lt_of_le_of_lt h1 hdlt
    exact lt_of_pow2_lt h2
  have hpos : 2 ^ k - d > 0 := by omega
  apply v2_eq_of_dvd_and_not_dvd (2 ^ k - d) (v2 d) hpos
  · have h1 : 2 ^ v2 d ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ v2 d ∣ d := pow_v2_dvd d hd
    exact Nat.dvd_sub h1 h2
  · intro hsub
    have h1 : 2 ^ (v2 d + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have hsum : (2 ^ k - d) + d = 2 ^ k := Nat.sub_add_cancel (by omega)
    have h2 : 2 ^ (v2 d + 1) ∣ d := by
      have : 2 ^ (v2 d + 1) ∣ (2 ^ k - d) + d := by rw [hsum]; exact h1
      exact (Nat.dvd_add_right hsub).mp this
    exact not_pow_v2_succ_dvd d hd h2
