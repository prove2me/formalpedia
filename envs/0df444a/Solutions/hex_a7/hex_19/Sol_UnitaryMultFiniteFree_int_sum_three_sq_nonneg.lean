-- Prove2me | solution 1 for UnitaryMultFiniteFree.int_sum_three_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:13:00.558169+00:00
-- url     : https://prove2.me/submissions/ba9819ea-e75d-403c-af9d-7cacf210b677

import Theorems.hex_fb.hex_d9.Thm_UnitaryMultFiniteFree_int_sq_nonneg
import Theorems.hex_30.hex_eb.Thm_UnitaryMultFiniteFree_int_sum_two_sq_nonneg

open UnitaryMultFiniteFree

theorem solution (x y z : Int) : 0 ≤ x * x + y * y + z * z :=
  Int.add_nonneg (int_sum_two_sq_nonneg x y) (int_sq_nonneg z)
