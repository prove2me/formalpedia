-- Prove2me | solution 2 for CovariantQECGeometry.minkowski_l2_list_squared
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:58:01.582316+00:00
-- url     : https://prove2.me/submissions/a3c9fb62-15b5-4bef-a2e2-00f12dab68d6

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_b3.hex_85.Thm_CovariantQECGeometry_cauchy_schwarz_list
import Theorems.hex_f3.hex_5e.Thm_CovariantQECGeometry_sumSqAdd_expand

open CovariantQECGeometry

theorem solution (xs : List (Int × Int)) :
    (sumSqAdd xs - sumSqFst xs - sumSqSnd xs) ^ 2 ≤ 4 * sumSqFst xs * sumSqSnd xs := by
  have hexp := sumSqAdd_expand xs
  have hcs := cauchy_schwarz_list xs
  have hdiff : sumSqAdd xs - sumSqFst xs - sumSqSnd xs = 2 * sumProd xs := by omega
  rw [hdiff]
  grind
