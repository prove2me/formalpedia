-- Prove2me | solution 1 for Hodge1Core.wheel_odd_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:19:16.76392+00:00
-- url     : https://prove2.me/submissions/127da2ae-9ca7-4032-b875-816c096181d8

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    luc n ∣ ((n + 1) * luc n) / Nat.gcd (n + 1) (luc n) := by
  have hd : Nat.gcd (n + 1) (luc n) ∣ (n + 1) := Nat.gcd_dvd_left (n + 1) (luc n)
  rw [Nat.mul_comm (n + 1) (luc n), Nat.mul_div_assoc (luc n) hd]
  exact Nat.dvd_mul_right (luc n) _
