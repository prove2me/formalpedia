-- Prove2me | solution 1 for CovariantQECGeometry.sumSqFst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:51:47.591742+00:00
-- url     : https://prove2.me/submissions/2349af81-d3ce-44e1-a559-7ce5b8ba094a

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_30.hex_de.Thm_CovariantQECGeometry_int_mul_self_nonneg

open CovariantQECGeometry

theorem solution : ∀ xs : List (Int × Int), 0 ≤ sumSqFst xs
  | [] => by simp [sumSqFst]
  | (a, _) :: xs => by
      have h1 : 0 ≤ a * a := int_mul_self_nonneg a
      have h2 : 0 ≤ sumSqFst xs := solution xs
      simp [sumSqFst]
      omega
