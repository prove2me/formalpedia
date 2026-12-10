-- Prove2me | solution 1 for YM227.sq_sum_decomp_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:24:30.264223+00:00
-- url     : https://prove2.me/submissions/1519f4c4-1408-4545-aff9-0b4a7ccc3554

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_fd.hex_9c.Thm_YM227_add_comm_z
import Theorems.hex_a0.hex_ef.Thm_YM227_add_mul_z
import Theorems.hex_ba.hex_ad.Thm_YM227_mul_add_z
import Theorems.hex_74.hex_a3.Thm_YM227_mul_comm_z
import Theorems.hex_9f.hex_a6.Thm_YM227_two_mul_z

open YM227

theorem solution (xs : List Nat) :
    sumNat xs * sumNat xs = sumSqNat xs + 2 * pairSumNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (x + sumNat xs) * (x + sumNat xs) = (x * x + sumSqNat xs) + 2 * (x * sumNat xs + pairSumNat xs)
    have h1 : (x + sumNat xs) * (x + sumNat xs) =
        x * x + 2 * (x * sumNat xs) + sumNat xs * sumNat xs := by
      rw [add_mul_z, mul_add_z, mul_add_z, mul_comm_z (sumNat xs) x]
      rw [add_assoc_z (x * x) (x * sumNat xs), ← add_assoc_z (x * sumNat xs) (x * sumNat xs)]
      rw [← two_mul_z (x * sumNat xs), ← add_assoc_z (x * x)]
    rw [h1, ih, mul_add_z]
    -- (x*x + 2*(x*S)) + (Q + 2*P) = (x*x + Q) + (2*(x*S) + 2*P)
    rw [add_assoc_z (x * x) (2 * (x * sumNat xs)), ← add_assoc_z (2 * (x * sumNat xs)) (sumSqNat xs)]
    rw [add_comm_z (2 * (x * sumNat xs)) (sumSqNat xs)]
    rw [add_assoc_z (sumSqNat xs) (2 * (x * sumNat xs)), ← add_assoc_z (x * x)]
