-- Prove2me | solution 1 for Airr_8Y0B2W.cleared_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:25:16.0716+00:00
-- url     : https://prove2.me/submissions/8cead11d-fd2f-40a1-8408-8dfd0426e4a9

import Theorems.hex_c4.hex_20.Thm_Airr_8Y0B2W_add_mul_z
import Theorems.hex_02.hex_ad.Thm_Airr_8Y0B2W_mul_assoc_z
import Theorems.hex_7c.hex_cf.Thm_Airr_8Y0B2W_mul_lcomm_z

open Airr_8Y0B2W

theorem solution (m q2 : Nat) :
    256 * q2 * q2 + 64 * q2 * m + 4 * (m * m) =
    (16 * q2 + 2 * m) * (16 * q2 + 2 * m) := by
  have h1 : (16 * q2 + 2 * m) * (16 * q2 + 2 * m) =
      (16 * q2) * (16 * q2) + (16 * q2) * (2 * m) +
      ((2 * m) * (16 * q2) + (2 * m) * (2 * m)) := by
    rw [add_mul_z, Nat.mul_add, Nat.mul_add, Nat.add_assoc]
  have h2 : (16 * q2) * (16 * q2) = 256 * q2 * q2 := by
    rw [mul_assoc_z, mul_lcomm_z q2 16 q2, ← mul_assoc_z 16 16, ← mul_assoc_z]
  have h3 : (16 * q2) * (2 * m) = 32 * q2 * m := by
    rw [mul_assoc_z, mul_lcomm_z q2 2 m, ← mul_assoc_z 16 2, ← mul_assoc_z]
  have h4 : (2 * m) * (16 * q2) = 32 * q2 * m := by
    rw [Nat.mul_comm (2 * m) (16 * q2)]
    exact h3
  have h5 : (2 * m) * (2 * m) = 4 * (m * m) := by
    rw [mul_assoc_z, mul_lcomm_z m 2 m, ← mul_assoc_z 2 2]
  have h6 : 32 * q2 * m + 32 * q2 * m = 64 * q2 * m := by
    rw [← add_mul_z, ← add_mul_z]
  exact Eq.symm (by
    rw [h1, h2, h3, h4, h5, ← Nat.add_assoc, Nat.add_assoc (256 * q2 * q2), h6])
