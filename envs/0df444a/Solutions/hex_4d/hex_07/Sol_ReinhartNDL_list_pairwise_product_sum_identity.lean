-- Prove2me | solution 1 for ReinhartNDL.list_pairwise_product_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:39:07.568165+00:00
-- url     : https://prove2.me/submissions/f902d762-8025-46eb-81fb-44878de5eb72

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_7f.hex_fa.Thm_ReinhartNDL_sq_add

open ReinhartNDL

theorem solution (ys : List Int) :
    2 * pairwiseProdSum ys = listSum ys * listSum ys - listSqSum ys := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, listSqSum, pairwiseProdSum]
    rw [sq_add x (listSum xs)]
    omega
