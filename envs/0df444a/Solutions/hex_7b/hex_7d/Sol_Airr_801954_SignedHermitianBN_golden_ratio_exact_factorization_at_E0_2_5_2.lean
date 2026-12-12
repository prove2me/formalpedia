-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.golden_ratio_exact_factorization_at_E0_2_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:11:06.532598+00:00
-- url     : https://prove2.me/submissions/c111359a-76c4-41e5-892b-38f5a8f374d3

import Theorems.hex_48.hex_a1.Thm_Airr_801954_SignedHermitianBN_int_mul4
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_19.hex_a8.Thm_Airr_801954_SignedHermitianBN_int_sub_sq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (Phi : Int) :
    10 * Phi * (5 * Phi - 2) ^ 2 - 2 =
      2 * (5 * Phi - 1) * (25 * Phi ^ 2 - 15 * Phi + 1) := by
  rw [int_pow2_eq, int_pow2_eq, int_sub_sq]
  have h1 : (5 * Phi) * (5 * Phi) = 25 * (Phi * Phi) := by rw [int_mul4 5 Phi 5 Phi]; omega
  have h1b : 2 * (5 * Phi * 2) = 20 * Phi := by omega
  have h2 : 10 * Phi * (25 * (Phi * Phi) - 20 * Phi + 4) =
            250 * (Phi * Phi * Phi) - 200 * (Phi * Phi) + 40 * Phi := by
    rw [Int.mul_add, Int.mul_sub]
    have a : 10 * Phi * (25 * (Phi * Phi)) = 250 * (Phi * Phi * Phi) := by
      have s1 : 10 * Phi * (25 * (Phi * Phi)) = (10 * 25) * (Phi * (Phi * Phi)) :=
        int_mul4 10 Phi 25 (Phi * Phi)
      have s2 : Phi * (Phi * Phi) = Phi * Phi * Phi := (Int.mul_assoc Phi Phi Phi).symm
      rw [s1, s2]; omega
    have c : 10 * Phi * (20 * Phi) = 200 * (Phi * Phi) := by rw [int_mul4 10 Phi 20 Phi]; omega
    omega
  have h3 : 2 * (5 * Phi - 1) * (25 * (Phi * Phi) - 15 * Phi + 1) =
            250 * (Phi * Phi * Phi) - 200 * (Phi * Phi) + 40 * Phi - 2 := by
    have a : 2 * (5 * Phi - 1) = 10 * Phi - 2 := by omega
    rw [a, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
    have b : 10 * Phi * (25 * (Phi * Phi)) = 250 * (Phi * Phi * Phi) := by
      have s1 : 10 * Phi * (25 * (Phi * Phi)) = (10 * 25) * (Phi * (Phi * Phi)) :=
        int_mul4 10 Phi 25 (Phi * Phi)
      have s2 : Phi * (Phi * Phi) = Phi * Phi * Phi := (Int.mul_assoc Phi Phi Phi).symm
      rw [s1, s2]; omega
    have c : 10 * Phi * (15 * Phi) = 150 * (Phi * Phi) := by rw [int_mul4 10 Phi 15 Phi]; omega
    have d : 2 * (25 * (Phi * Phi)) = 50 * (Phi * Phi) := by rw [← Int.mul_assoc]; rfl
    omega
  have h1c : (2 : Int) * 2 = 4 := by decide
  rw [h1, h1b, h1c]
  omega
