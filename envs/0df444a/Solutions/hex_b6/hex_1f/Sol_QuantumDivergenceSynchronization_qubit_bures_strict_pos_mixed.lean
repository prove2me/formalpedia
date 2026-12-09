-- Prove2me | solution 1 for QuantumDivergenceSynchronization.qubit_bures_strict_pos_mixed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:45:10.694384+00:00
-- url     : https://prove2.me/submissions/c1c6cbb2-8662-4e17-bb0d-d44b1eb25f16

import Theorems.hex_6f.hex_54.Thm_QuantumDivergenceSynchronization_mul_nonneg_of_nonneg
import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos
import Theorems.hex_1c.hex_6b.Thm_QuantumDivergenceSynchronization_sq_nonneg

open QuantumDivergenceSynchronization

theorem solution (p q a b : Int)
    (hp : 0 < p) (hpq : p < q) (hb : 0 < b) (ha : -b ≤ a) :
    0 < 4 * (q * q) * b - (p * p) * (3 * b - a) := by
  have h1 : p * p < q * q := by
    have hdiff : q * q - p * p = (q - p) * (q + p) := by
      simp only [Int.sub_mul, Int.mul_add]
      have hc : p * q = q * p := Int.mul_comm p q
      rw [hc]
      omega
    have hpos : 0 < (q - p) * (q + p) := mul_pos_of_pos _ _ (by omega) (by omega)
    omega
  have h2 : (p * p) * (3 * b - a) ≤ (p * p) * (4 * b) := by
    have hpp : 0 ≤ p * p := sq_nonneg p
    have hba : 0 ≤ 4 * b - (3 * b - a) := by omega
    have hmul := mul_nonneg_of_nonneg (p * p) (4 * b - (3 * b - a)) hpp hba
    rw [Int.mul_sub] at hmul
    omega
  have h3 : (p * p) * (4 * b) < (q * q) * (4 * b) := by
    have hdiff : (q * q) * (4 * b) - (p * p) * (4 * b) = (q * q - p * p) * (4 * b) := by
      rw [Int.sub_mul]
    have hpos : 0 < (q * q - p * p) * (4 * b) := mul_pos_of_pos _ _ (by omega) (by omega)
    omega
  have h4 : (q * q) * (4 * b) = 4 * (q * q) * b := by
    rw [← Int.mul_assoc, Int.mul_comm (q * q) 4]
  omega
