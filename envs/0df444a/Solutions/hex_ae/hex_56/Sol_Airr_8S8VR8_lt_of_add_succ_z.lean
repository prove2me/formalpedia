-- Prove2me | solution 1 for Airr_8S8VR8.lt_of_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:21:23.330494+00:00
-- url     : https://prove2.me/submissions/4edcf83a-1dd4-4de9-8660-aa5ee15b3c79

import Theorems.hex_ad.hex_76.Thm_Airr_8S8VR8_succ_le_add_succ_z

open Airr_8S8VR8

theorem solution {a b k : Nat} (h : a + Nat.succ k = b) : a < b := by
  have h1 : Nat.succ a ≤ a + Nat.succ k := succ_le_add_succ_z a k
  rw [h] at h1
  exact h1
