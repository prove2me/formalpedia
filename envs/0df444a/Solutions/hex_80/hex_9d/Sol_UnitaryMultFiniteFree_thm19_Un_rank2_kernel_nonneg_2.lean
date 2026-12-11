-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm19_Un_rank2_kernel_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:18:34.435453+00:00
-- url     : https://prove2.me/submissions/da78a87d-ade8-4828-886b-d863d05021e8

import Theorems.hex_06.hex_1b.Thm_UnitaryMultFiniteFree_int_mul_nonneg
import Theorems.hex_fb.hex_d9.Thm_UnitaryMultFiniteFree_int_sq_nonneg

open UnitaryMultFiniteFree

theorem solution (n w1 w2 : Int) (hn : 3 ≤ n) :
    0 ≤ (n - 2) * (w1 * w1) + n * (w2 * w2) :=
  Int.add_nonneg
    (int_mul_nonneg (by omega) (int_sq_nonneg w1))
    (int_mul_nonneg (by omega) (int_sq_nonneg w2))
