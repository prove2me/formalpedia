-- Prove2me | solution 1 for YM227.two_mul_cross_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:24:52.341803+00:00
-- url     : https://prove2.me/submissions/e21295f7-1065-4326-bc53-cd06d4a7fd33

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_fd.hex_9c.Thm_YM227_add_comm_z
import Theorems.hex_f6.hex_dd.Thm_YM227_add_le_add_z
import Theorems.hex_ba.hex_ad.Thm_YM227_mul_add_z
import Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z
import Theorems.hex_c5.hex_2b.Thm_YM227_two_mul_le_sum_sq

open YM227

theorem solution (a : Nat) (xs : List Nat) :
    2 * (a * sumNat xs) <= xs.length * (a * a) + sumSqNat xs := by
  induction xs with
  | nil =>
    exact Nat.zero_le _
  | cons y ys ih =>
    show 2 * (a * (y + sumNat ys)) <= (ys.length + 1) * (a * a) + (y * y + sumSqNat ys)
    have h1 : 2 * (a * (y + sumNat ys)) = 2 * (a * y) + 2 * (a * sumNat ys) := by
      rw [mul_add_z, mul_add_z]
    have h2 : (ys.length + 1) * (a * a) + (y * y + sumSqNat ys) =
        (a * a + y * y) + (ys.length * (a * a) + sumSqNat ys) := by
      rw [succ_mul_z ys.length (a * a)]
      rw [add_assoc_z (ys.length * (a * a)) (a * a), ← add_assoc_z (a * a) (y * y)]
      rw [add_comm_z (ys.length * (a * a)) (a * a + y * y + sumSqNat ys)]
      rw [add_assoc_z (a * a + y * y) (sumSqNat ys), add_comm_z (sumSqNat ys)]
    rw [h1, h2]
    exact add_le_add_z (two_mul_le_sum_sq a y) ih
