-- Prove2me | solution 1 for QDeformedDiscreteRicci.alt_excess_v1_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:11:54.926609+00:00
-- url     : https://prove2.me/submissions/65e196bf-b635-4895-8d8d-7cad56a7b3b8

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg
import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q Q : Int) (hq : 2 ≤ q) (hQ : 4 ≤ Q) :
    0 < (Q * q + 1) * (Q * (q * q) - 1) := by
  have hq2 : 4 ≤ q * q := by
    have h := int_mul_nonneg (show 0 ≤ q - 2 by omega) (show 0 ≤ q + 2 by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add] at h
    have c : 2 * q = q * 2 := Int.mul_comm 2 q
    omega
  have hQq : 0 < Q * q := int_mul_pos (by omega) (by omega)
  have hQqq : 16 ≤ Q * (q * q) := by
    have h := int_mul_nonneg (show 0 ≤ Q - 4 by omega) (show 0 ≤ q * q - 4 by omega)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
    have c : 4 * (q * q) = (q * q) * 4 := Int.mul_comm 4 (q * q)
    omega
  exact int_mul_pos (by omega) (by omega)
