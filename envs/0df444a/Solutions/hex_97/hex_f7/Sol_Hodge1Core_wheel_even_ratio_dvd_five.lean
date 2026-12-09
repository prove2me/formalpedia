-- Prove2me | solution 1 for Hodge1Core.wheel_even_ratio_dvd_five
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:20:07.536622+00:00
-- url     : https://prove2.me/submissions/ca9cf6ff-8cef-489f-9bd1-ad9733a6ec89

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    (Nat.gcd (n + 1) (5 * fib n)) / (Nat.gcd (n + 1) (fib n)) ∣ 5 := by
  have hg_dvd_h : Nat.gcd (n + 1) (fib n) ∣ Nat.gcd (n + 1) (5 * fib n) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ 5))
  have hh_dvd_5g : Nat.gcd (n + 1) (5 * fib n) ∣ 5 * Nat.gcd (n + 1) (fib n) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ 5)) (Nat.gcd_dvd_right _ _)
  rcases hh_dvd_5g with ⟨k, hk⟩
  have hpos : 0 < Nat.gcd (n + 1) (fib n) := Nat.gcd_pos_of_pos_left (fib n) (Nat.succ_pos n)
  refine ⟨k, ?_⟩
  have hmul : Nat.gcd (n + 1) (fib n) * ((Nat.gcd (n + 1) (5 * fib n) / Nat.gcd (n + 1) (fib n)) * k)
      = Nat.gcd (n + 1) (fib n) * 5 := by
    calc
      Nat.gcd (n + 1) (fib n) * ((Nat.gcd (n + 1) (5 * fib n) / Nat.gcd (n + 1) (fib n)) * k)
          = (Nat.gcd (n + 1) (fib n) * (Nat.gcd (n + 1) (5 * fib n) / Nat.gcd (n + 1) (fib n))) * k := by ac_rfl
      _ = Nat.gcd (n + 1) (5 * fib n) * k := by rw [Nat.mul_div_cancel' hg_dvd_h]
      _ = 5 * Nat.gcd (n + 1) (fib n) := hk.symm
      _ = Nat.gcd (n + 1) (fib n) * 5 := Nat.mul_comm _ _
  exact (Nat.eq_of_mul_eq_mul_left hpos hmul).symm
