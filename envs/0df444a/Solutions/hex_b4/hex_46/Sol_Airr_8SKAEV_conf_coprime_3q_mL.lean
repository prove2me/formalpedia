-- Prove2me | solution 1 for Airr_8SKAEV.conf_coprime_3q_mL
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:48:24.0992+00:00
-- url     : https://prove2.me/submissions/42ded420-6a20-490f-9614-37309105bb2f

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (t : Nat) :
    Nat.gcd (3 * (4 * t + 1)) (9 * t + 2) = 1 := by
  have h : 3 * (3 * (4 * t + 1)) = 4 * (9 * t + 2) + 1 := by omega
  have hg := Nat.gcd_dvd_left (3 * (4 * t + 1)) (9 * t + 2)
  have hg2 := Nat.gcd_dvd_right (3 * (4 * t + 1)) (9 * t + 2)
  have h3 := Nat.dvd_mul_left_of_dvd hg 3
  have h4 := Nat.dvd_mul_left_of_dvd hg2 4
  rw [h] at h3
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h4).mp h3)
