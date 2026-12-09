-- Prove2me | solution 1 for QDeformedDiscreteRicci.alt_excess_f_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:12:28.038534+00:00
-- url     : https://prove2.me/submissions/1f86eb85-1553-463a-8b09-aee506d956a8

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg
import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q Q : Int) (hq : 2 ≤ q) (hQ : 4 ≤ Q) :
    0 < (Q * Q) * q * (q * q + 2) - Q * q * (q + 1) - 1 := by
  have h1 : q + 1 ≤ q * q + 2 := by
    have h := int_mul_nonneg (show 0 ≤ q - 2 by omega) (show 0 ≤ q + 1 by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one] at h
    have c : 2 * q = q * 2 := Int.mul_comm 2 q
    omega
  have hQ2 : 4 * Q ≤ Q * Q := by
    have h := int_mul_nonneg (show 0 ≤ Q - 4 by omega) (show 0 ≤ Q by omega)
    rw [Int.sub_mul] at h; omega
  have hQq_pos : 0 < Q * q := int_mul_pos (by omega) (by omega)
  have h2 : Q * q + 1 ≤ (Q * Q) * q := by
    have h := int_mul_nonneg (show 0 ≤ Q * Q - 4 * Q by omega) (show 0 ≤ q by omega)
    rw [Int.sub_mul, Int.mul_assoc 4 Q q] at h
    omega
  have h3a : (Q * q + 1) * (q + 1) ≤ (Q * Q) * q * (q + 1) := by
    have h := int_mul_nonneg (show 0 ≤ (Q * Q) * q - (Q * q + 1) by omega) (show 0 ≤ q + 1 by omega)
    rw [Int.sub_mul] at h; omega
  have h3b : (Q * Q) * q * (q + 1) ≤ (Q * Q) * q * (q * q + 2) := by
    have h := int_mul_nonneg (show 0 ≤ (Q * Q) * q by omega) (show 0 ≤ (q * q + 2) - (q + 1) by omega)
    rw [Int.mul_sub] at h; omega
  have h4 : (Q * q + 1) * (q + 1) = Q * q * (q + 1) + (q + 1) := by
    rw [Int.add_mul, Int.one_mul]
  omega
