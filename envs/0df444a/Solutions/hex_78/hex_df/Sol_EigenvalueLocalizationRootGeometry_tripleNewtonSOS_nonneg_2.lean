-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.tripleNewtonSOS_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:11:25.887131+00:00
-- url     : https://prove2.me/submissions/24d9d9e2-8ae6-44a1-9539-679695bd3d52

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_2a.hex_46.Thm_EigenvalueLocalizationRootGeometry_sq_nonneg_int

open EigenvalueLocalizationRootGeometry

theorem solution (a b c : Int) : 0 ≤ tripleNewtonSOS a b c := by
  simp only [tripleNewtonSOS]
  have h1 : 0 ≤ a ^ 2 * (b - c) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h2 : 0 ≤ b ^ 2 * (c - a) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h3 : 0 ≤ c ^ 2 * (a - b) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  omega
