-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.tangent_concavity_amgm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:10:09.167011+00:00
-- url     : https://prove2.me/submissions/5548d74f-4c81-4c07-94fa-4745733afc22

import Theorems.hex_54.hex_5b.Thm_Airr_801954_SignedHermitianBN_int_add_sq
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_19.hex_a8.Thm_Airr_801954_SignedHermitianBN_int_sub_sq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (s0 y : Int) :
    (s0 ^ 2 + y) ^ 2 - 4 * s0 ^ 2 * y = (s0 ^ 2 - y) ^ 2 := by
  rw [int_pow2_eq, int_pow2_eq, int_pow2_eq, int_add_sq, int_sub_sq]
  have h : 4 * (s0 * s0) * y = 4 * ((s0 * s0) * y) := Int.mul_assoc 4 (s0 * s0) y
  omega
