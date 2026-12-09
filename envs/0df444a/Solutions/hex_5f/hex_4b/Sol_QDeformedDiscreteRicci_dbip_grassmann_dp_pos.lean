-- Prove2me | solution 1 for QDeformedDiscreteRicci.dbip_grassmann_dp_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:12:55.743179+00:00
-- url     : https://prove2.me/submissions/b90fc45b-a891-4e34-8398-05b078da70f1

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg

open QDeformedDiscreteRicci

theorem solution (q : Int) (hq : 2 ≤ q) :
    4 ≤ q * q ∧ 2 ≤ q := by
  have h := int_mul_nonneg (show 0 ≤ q - 2 by omega) (show 0 ≤ q + 2 by omega)
  rw [Int.sub_mul, Int.mul_add, Int.mul_add] at h
  have c : 2 * q = q * 2 := Int.mul_comm 2 q
  constructor
  · omega
  · exact hq
