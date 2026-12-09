-- Prove2me | solution 1 for TwistedTorusDoubleLoopCore.thm1_inverse_numerator_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:37:34.680108+00:00
-- url     : https://prove2.me/submissions/7e07d405-479d-4f86-86c6-68fae68d8ed6

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW
import Theorems.hex_23.hex_6f.Thm_TwistedTorusDoubleLoopCore_bezout_c_lam0
import Theorems.hex_fe.hex_dc.Thm_TwistedTorusDoubleLoopCore_dvd_one_of_sub_one

open TwistedTorusDoubleLoopCore

theorem solution (p r : Nat) :
    let q := 2 * p + 1
    let m := 2 * r + 1
    let c := q * q + q * m - 1
    Nat.gcd c q = 1 ∧
    Nat.gcd c (lam0OddOdd p r) = 1 ∧
    Nat.gcd c (q * q * lam0OddOdd p r) = 1 := by
  dsimp only
  let q := 2 * p + 1
  let m := 2 * r + 1
  let c := q * q + q * m - 1
  change Nat.gcd c q = 1 ∧ Nat.gcd c (lam0OddOdd p r) = 1 ∧ Nat.gcd c (q * q * lam0OddOdd p r) = 1
  have hq_pos : 1 ≤ q := by omega
  have hqm_pos : 1 ≤ q * (q + m) := Nat.mul_pos hq_pos (by omega)
  have hc_eq : c = q * (q + m) - 1 := by
    have : q * q + q * m = q * (q + m) := (Nat.mul_add q q m).symm
    omega
  have hgcd_q : Nat.gcd c q = 1 := by
    have hd1 : Nat.gcd c q ∣ q := Nat.gcd_dvd_right c q
    have hd2 : Nat.gcd c q ∣ q * (q + m) - 1 := by rw [← hc_eq]; exact Nat.gcd_dvd_left c q
    exact dvd_one_of_sub_one hd1 hd2 hqm_pos
  have hgcd_lam : Nat.gcd c (lam0OddOdd p r) = 1 := by
    let d := Nat.gcd c (lam0OddOdd p r)
    change d = 1
    have hdc : d ∣ c := Nat.gcd_dvd_left c _
    have hdl : d ∣ lam0OddOdd p r := Nat.gcd_dvd_right c _
    have hbez : m * c = 4 * lam0OddOdd p r + q := bezout_c_lam0 p r
    have hdmc : d ∣ m * c := Nat.dvd_trans hdc (Nat.dvd_mul_left c m)
    have hd4l : d ∣ 4 * lam0OddOdd p r := Nat.dvd_trans hdl (Nat.dvd_mul_left _ 4)
    have hdq : d ∣ q := by
      have hsub : d ∣ m * c - 4 * lam0OddOdd p r := Nat.dvd_sub hdmc hd4l
      have hqeq : m * c - 4 * lam0OddOdd p r = q := by omega
      rw [← hqeq]
      exact hsub
    have hdg : d ∣ Nat.gcd c q := Nat.dvd_gcd hdc hdq
    rw [hgcd_q] at hdg
    exact Nat.eq_one_of_dvd_one hdg
  have hgcd_q2 : Nat.gcd c (q * q) = 1 := by
    exact Nat.Coprime.mul_right hgcd_q hgcd_q
  have hgcd_full : Nat.gcd c (q * q * lam0OddOdd p r) = 1 := by
    exact Nat.Coprime.mul_right hgcd_q2 hgcd_lam
  exact ⟨hgcd_q, hgcd_lam, hgcd_full⟩
