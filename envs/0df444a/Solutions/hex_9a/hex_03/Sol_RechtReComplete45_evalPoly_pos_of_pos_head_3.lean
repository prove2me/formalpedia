-- Prove2me | solution 3 for RechtReComplete45.evalPoly_pos_of_pos_head
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:32:10.001717+00:00
-- url     : https://prove2.me/submissions/e65a607d-9194-4004-b465-b3f35651547d

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Theorems.hex_e3.hex_ee.Thm_RechtReComplete45_evalPoly_nonneg

open RechtReComplete45

theorem solution (a : Int) (rest : List Int) (y : Int) (hy : y ≥ 0)
    (ha : a > 0) (hrest : ∀ c ∈ rest, c ≥ 0) : evalPoly (a :: rest) y > 0 := by
  simp only [evalPoly]
  have hr : evalPoly rest y ≥ 0 := evalPoly_nonneg rest y hy hrest
  have hm : y * evalPoly rest y ≥ 0 := Int.mul_nonneg hy hr
  omega
