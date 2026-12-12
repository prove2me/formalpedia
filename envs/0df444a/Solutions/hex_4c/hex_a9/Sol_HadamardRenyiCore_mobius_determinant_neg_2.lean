-- Prove2me | solution 2 for HadamardRenyiCore.mobius_determinant_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:03:08.979165+00:00
-- url     : https://prove2.me/submissions/6f8dbb6f-999a-4f2c-820f-50495e73bdbe

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s p q : Int) (hs : 1 < s) (hq : 0 < q)
    (hlo : q < s * p) (hhi : 2 * (s * p) ≤ (s + 1) * q) :
    -(((s * p - q) * (s * p - q)) * ((s * s) * (q * q) - 2 * ((s * p) * q) + q * q)) < 0 := by
  have ht_pos : 0 < s * p - q := by omega
  have ht2_pos : 0 < (s * p - q) * (s * p - q) := Int.mul_pos ht_pos ht_pos
  have h1 : 2 * (s * p) * q ≤ (s + 1) * q * q :=
    Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt hq)
  have h1' : 2 * ((s * p) * q) ≤ (s + 1) * (q * q) := by
    rw [← Int.mul_assoc 2 (s * p) q, ← Int.mul_assoc (s + 1) q q]; exact h1
  have hsq : (s * s) * (q * q) - (s + 1) * (q * q) + q * q = (s * (s - 1)) * (q * q) := by
    have a2 : s * (s - 1) = s * s - s := by rw [Int.mul_sub, Int.mul_one]
    rw [a2, Int.sub_mul, Int.add_mul, Int.one_mul]; omega
  have hss1 : 0 < s * (s - 1) := Int.mul_pos (by omega) (by omega)
  have hfac_pos : 0 < (s * (s - 1)) * (q * q) := Int.mul_pos hss1 (Int.mul_pos hq hq)
  have hmid_pos : 0 < (s * s) * (q * q) - 2 * ((s * p) * q) + q * q := by omega
  have hprod : 0 < ((s * p - q) * (s * p - q)) * ((s * s) * (q * q) - 2 * ((s * p) * q) + q * q) :=
    Int.mul_pos ht2_pos hmid_pos
  omega
