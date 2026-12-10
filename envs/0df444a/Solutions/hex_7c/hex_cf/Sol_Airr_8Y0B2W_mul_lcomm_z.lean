-- Prove2me | solution 1 for Airr_8Y0B2W.mul_lcomm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:24:59.443702+00:00
-- url     : https://prove2.me/submissions/5d7fdb5f-c1ce-436a-952e-8757dd000bd7

import Theorems.hex_02.hex_ad.Thm_Airr_8Y0B2W_mul_assoc_z

open Airr_8Y0B2W

theorem solution (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc_z, Nat.mul_comm a b, mul_assoc_z]
