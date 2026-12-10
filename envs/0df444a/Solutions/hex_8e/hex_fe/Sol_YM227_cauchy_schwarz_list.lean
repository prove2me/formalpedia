-- Prove2me | solution 1 for YM227.cauchy_schwarz_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:25:09.314021+00:00
-- url     : https://prove2.me/submissions/699ba496-3a38-4a9f-8e61-055788d545d7

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_fd.hex_9c.Thm_YM227_add_comm_z
import Theorems.hex_f6.hex_dd.Thm_YM227_add_le_add_z
import Theorems.hex_a0.hex_ef.Thm_YM227_add_mul_z
import Theorems.hex_0f.hex_ae.Thm_YM227_le_refl_z
import Theorems.hex_ba.hex_ad.Thm_YM227_mul_add_z
import Theorems.hex_74.hex_a3.Thm_YM227_mul_comm_z
import Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z
import Theorems.hex_b0.hex_d5.Thm_YM227_two_mul_cross_le
import Theorems.hex_9f.hex_a6.Thm_YM227_two_mul_z

open YM227

theorem solution (xs : List Nat) :
    sumNat xs * sumNat xs <= xs.length * sumSqNat xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    show (x + sumNat xs) * (x + sumNat xs) <= (xs.length + 1) * (x * x + sumSqNat xs)
    have h1 : (x + sumNat xs) * (x + sumNat xs) =
        (x * x + 2 * (x * sumNat xs)) + sumNat xs * sumNat xs := by
      rw [add_mul_z, mul_add_z, mul_add_z, mul_comm_z (sumNat xs) x]
      rw [add_assoc_z (x * x) (x * sumNat xs), ← add_assoc_z (x * sumNat xs) (x * sumNat xs)]
      rw [← two_mul_z (x * sumNat xs), ← add_assoc_z (x * x)]
    have h2 : (xs.length + 1) * (x * x + sumSqNat xs) =
        (x * x + (xs.length * (x * x) + sumSqNat xs)) + xs.length * sumSqNat xs := by
      rw [succ_mul_z xs.length, mul_add_z]
      -- (xs.length * (x*x) + xs.length * Q) + (x*x + Q)
      rw [add_assoc_z (xs.length * (x * x)) (xs.length * sumSqNat xs)]
      rw [add_comm_z (xs.length * sumSqNat xs) (x * x + sumSqNat xs)]
      rw [← add_assoc_z (xs.length * (x * x)) (x * x + sumSqNat xs)]
      -- (xs.length*(x*x) + (x*x + Q)) + xs.length*Q
      have hr : xs.length * (x * x) + (x * x + sumSqNat xs) = x * x + (xs.length * (x * x) + sumSqNat xs) := by
        rw [← add_assoc_z, add_comm_z (xs.length * (x * x)) (x * x), add_assoc_z]
      rw [hr]
    rw [h1, h2]
    exact add_le_add_z (add_le_add_z (le_refl_z (x * x)) (two_mul_cross_le x xs)) ih
