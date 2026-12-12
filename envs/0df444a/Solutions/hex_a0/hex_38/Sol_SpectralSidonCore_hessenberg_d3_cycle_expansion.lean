-- Prove2me | solution 1 for SpectralSidonCore.hessenberg_d3_cycle_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:06:52.6021+00:00
-- url     : https://prove2.me/submissions/7f8a2798-064b-4b30-9ec4-abaffa20f002

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution
    (t s1 s2 s3 u12 u23 u13 : Int) :
    (t - s1) * ((t - s2) * (t - s3) - (-u23) * (-2))
    - (-u12) * ((-2) * (t - s3) - (-u23) * 0)
    + (-u13) * ((-2) * (-2) - (t - s2) * 0)
    = (t - s1) * (t - s2) * (t - s3)
      - 2 * u12 * (t - s3) - 2 * u23 * (t - s1) - 4 * u13 := by
  have hA : (t - s1) * ((t - s2) * (t - s3) - (-u23) * (-2)) =
      (t - s1) * (t - s2) * (t - s3) - 2 * u23 * (t - s1) := by
    have h1 : (-u23) * (-2) = 2 * u23 := by
      rw [Int.neg_mul_neg, Int.mul_comm]
    rw [h1, Int.mul_sub, Int.mul_assoc, Int.mul_comm (t - s1) (2 * u23)]
  have hB : (-u12) * ((-2) * (t - s3) - (-u23) * 0) = 2 * u12 * (t - s3) := by
    rw [Int.mul_zero, Int.sub_zero, ← Int.mul_assoc, Int.neg_mul_neg, Int.mul_comm u12 2]
  have hC : (-u13) * ((-2) * (-2) - (t - s2) * 0) = -(4 * u13) := by
    rw [Int.mul_zero, Int.sub_zero]
    have h4 : (-2 : Int) * (-2) = 4 := rfl
    rw [h4, Int.neg_mul, Int.mul_comm u13 4]
  rw [hA, hB, hC]
  omega
