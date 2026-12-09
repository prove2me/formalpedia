-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.coprime_consecutive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:54:22.612634+00:00
-- url     : https://prove2.me/submissions/6f712af9-79a1-4b38-b61f-876e7003e80f

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution (m : Nat) : Nat.gcd m (m + 1) = 1 := by
  apply Nat.eq_one_of_dvd_one
  have h1 : Nat.gcd m (m + 1) ∣ m := Nat.gcd_dvd_left m (m + 1)
  have h2 : Nat.gcd m (m + 1) ∣ m + 1 := Nat.gcd_dvd_right m (m + 1)
  have hsub : Nat.gcd m (m + 1) ∣ (m + 1) - m := Nat.dvd_sub h2 h1
  rw [Nat.add_sub_cancel_left m 1] at hsub
  exact hsub
