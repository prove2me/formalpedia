-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.kn_square_energy_equality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:13:37.708803+00:00
-- url     : https://prove2.me/submissions/d05c48f3-d510-4302-a022-b1c49532b65f

import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_19.hex_a8.Thm_Airr_801954_SignedHermitianBN_int_sub_sq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (n : Int) :
    n * (n - 1) ^ 2 + n * (n - 1) = n ^ 2 * (n - 1) := by
  rw [int_pow2_eq (n - 1), int_pow2_eq n, int_sub_sq, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have a : n * (n * n) = (n * n) * n := (Int.mul_assoc n n n).symm
  rw [Int.mul_one, Int.mul_one, Int.mul_one]
  have b : n * (2 * n) = 2 * (n * n) := Int.mul_left_comm n 2 n
  omega
