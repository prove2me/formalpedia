-- Prove2me | solution 1 for QuantumChemotaxis.T09_witness_below_one_fifth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:00:23.753529+00:00
-- url     : https://prove2.me/submissions/76d858cf-ee71-4109-9e78-59c3f577446e

import Theorems.hex_83.hex_84.Thm_QuantumChemotaxis_sq_nonneg

open QuantumChemotaxis

theorem solution (y : Int) (hy : 0 < y) :
    (3 + 3 * y + 2 + y * y) - 9 * ((1 + y) * (1 + y)) < 0 := by
  have h : (1 + y) * (1 + y) = 1 + 2 * y + y * y := by
    simp only [Int.add_mul, Int.mul_add]
    omega
  rw [h]
  have hsq : 0 ≤ y * y := sq_nonneg y
  omega
