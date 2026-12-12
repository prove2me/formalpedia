-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.dnn_n2_base_case
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:13:49.219834+00:00
-- url     : https://prove2.me/submissions/a7873ffa-204c-436f-9e19-de73a971762f

import Theorems.hex_48.hex_a1.Thm_Airr_801954_SignedHermitianBN_int_mul4
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_19.hex_a8.Thm_Airr_801954_SignedHermitianBN_int_sub_sq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (s : Int) :
    2 * s ^ 2 + 2 * (1 - s) ^ 2 = (2 * s - 1) ^ 2 + 1 := by
  rw [int_pow2_eq, int_pow2_eq, int_pow2_eq, int_sub_sq, int_sub_sq]
  have a : (2 * s) * (2 * s) = 4 * (s * s) := by rw [int_mul4 2 s 2 s]; omega
  omega
