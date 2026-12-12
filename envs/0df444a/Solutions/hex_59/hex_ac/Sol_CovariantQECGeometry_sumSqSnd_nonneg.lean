-- Prove2me | solution 1 for CovariantQECGeometry.sumSqSnd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:52:04.241675+00:00
-- url     : https://prove2.me/submissions/f7366bd0-5f21-441a-86d9-f3943c7d59f9

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_30.hex_de.Thm_CovariantQECGeometry_int_mul_self_nonneg

open CovariantQECGeometry

theorem solution : ∀ xs : List (Int × Int), 0 ≤ sumSqSnd xs
  | [] => by simp [sumSqSnd]
  | (_, b) :: xs => by
      have h1 : 0 ≤ b * b := int_mul_self_nonneg b
      have h2 : 0 ≤ sumSqSnd xs := solution xs
      simp [sumSqSnd]
      omega
