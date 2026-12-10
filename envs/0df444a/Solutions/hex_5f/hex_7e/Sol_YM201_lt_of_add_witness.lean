-- Prove2me | solution 1 for YM201.lt_of_add_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:38:14.786869+00:00
-- url     : https://prove2.me/submissions/c8b81919-4066-4891-ba24-eeac79cc4675

import Theorems.hex_5d.hex_99.Thm_YM201_le_add_right_z

open YM201

theorem solution {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b :=
  Eq.ndrec (motive := fun x => Nat.succ a <= x) (le_add_right_z (Nat.succ a) k) h
