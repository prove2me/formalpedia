-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.kkt_mu_sq_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:09:35.393004+00:00
-- url     : https://prove2.me/submissions/27a3ba9e-5717-4503-b712-c31e81b23548

import Theorems.hex_48.hex_a1.Thm_Airr_801954_SignedHermitianBN_int_mul4
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (Phi s0 : Int) :
    2 * Phi ^ 2 * s0 + Phi * (4 * Phi * s0 - 1) - 2 * Phi * (Phi * s0 - Phi + s0) =
      Phi * (2 * Phi - 1) * (2 * s0 + 1) := by
  rw [int_pow2_eq]
  have e1 : 2 * (Phi * Phi) * s0 = 2 * ((Phi * Phi) * s0) := Int.mul_assoc 2 _ s0
  have e2 : Phi * (4 * Phi * s0 - 1) = 4 * ((Phi * Phi) * s0) - Phi := by
    rw [Int.mul_sub, Int.mul_one]
    have a : Phi * (4 * Phi * s0) = 4 * ((Phi * Phi) * s0) := by
      rw [Int.mul_assoc 4 Phi s0, Int.mul_left_comm Phi 4 (Phi * s0), ← Int.mul_assoc Phi Phi s0]
    omega
  have e3 : 2 * Phi * (Phi * s0 - Phi + s0) =
            2 * ((Phi * Phi) * s0) - 2 * (Phi * Phi) + 2 * (Phi * s0) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_assoc 2 Phi (Phi * s0), Int.mul_assoc 2 Phi Phi,
        Int.mul_assoc 2 Phi s0, ← Int.mul_assoc Phi Phi s0]
  have e4 : Phi * (2 * Phi - 1) * (2 * s0 + 1) =
            4 * ((Phi * Phi) * s0) + 2 * (Phi * Phi) - 2 * (Phi * s0) - Phi := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_one]
    have a : Phi * (2 * Phi) = 2 * (Phi * Phi) := Int.mul_left_comm Phi 2 Phi
    have b : (2 * (Phi * Phi)) * (2 * s0) = 4 * ((Phi * Phi) * s0) := by
      rw [int_mul4 2 (Phi * Phi) 2 s0]; omega
    have c : Phi * (2 * s0) = 2 * (Phi * s0) := Int.mul_left_comm Phi 2 s0
    rw [a, b, c]
    omega
  omega
