-- Prove2me | solution 1 for YM199.lt_of_add_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:21:27.444321+00:00
-- url     : https://prove2.me/submissions/525609f4-2a37-421d-9885-da40e0b61f83

import Theorems.hex_18.hex_ba.Thm_YM199_le_add_right_z

open YM199

theorem solution {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b :=
  Eq.ndrec (motive := fun x => Nat.succ a <= x) (le_add_right_z (Nat.succ a) k) h
