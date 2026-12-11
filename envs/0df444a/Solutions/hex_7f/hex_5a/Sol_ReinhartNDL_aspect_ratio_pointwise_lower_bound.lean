-- Prove2me | solution 1 for ReinhartNDL.aspect_ratio_pointwise_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:38:50.973925+00:00
-- url     : https://prove2.me/submissions/7b986c79-ae47-4fd3-bf9f-cb5de5de49b4

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_b5.hex_02.Thm_ReinhartNDL_aspect_ratio_branch_neg_identity
import Theorems.hex_c3.hex_5e.Thm_ReinhartNDL_aspect_ratio_branch_pos_identity
import Theorems.hex_37.hex_f2.Thm_ReinhartNDL_sq_nonneg_int

open ReinhartNDL

theorem solution (D d x z : Int)
    (hD : 1 ≤ D) (hd1 : 1 ≤ d) (hdD : d ≤ D) :
    4 * D * x * z ≤ d * ((D + 1) * ((x + z) * (x + z)) - 2 * (x * x + z * z)) := by
  let c : Int := (D + 1) * ((x + z) * (x + z)) - 2 * (x * x + z * z)
  have hDm1 : 0 ≤ D - 1 := by omega
  have hD0 : 0 ≤ D := by omega
  by_cases hc : 0 ≤ c
  · have h1 : c ≤ d * c := by
      have hdiff : 0 ≤ (d - 1) * c := Int.mul_nonneg (by omega) hc
      rw [Int.sub_mul, Int.one_mul] at hdiff
      omega
    have hid : c - 4 * D * x * z = (D - 1) * ((x - z) * (x - z)) :=
      aspect_ratio_branch_pos_identity D x z
    have hsq : 0 ≤ (D - 1) * ((x - z) * (x - z)) := Int.mul_nonneg hDm1 (sq_nonneg_int (x - z))
    change 4 * D * x * z ≤ d * c
    omega
  · have hcneg : c ≤ 0 := Int.le_of_lt (Int.not_le.mp hc)
    have h1 : D * c ≤ d * c := by
      have hdiff : 0 ≤ (D - d) * (-c) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.mul_neg, Int.mul_neg] at hdiff
      omega
    have hid : D * c - 4 * D * x * z = D * (D - 1) * ((x + z) * (x + z)) :=
      aspect_ratio_branch_neg_identity D x z
    have hDD1 : 0 ≤ D * (D - 1) := Int.mul_nonneg hD0 hDm1
    have hsq : 0 ≤ D * (D - 1) * ((x + z) * (x + z)) :=
      Int.mul_nonneg hDD1 (sq_nonneg_int (x + z))
    change 4 * D * x * z ≤ d * c
    omega
