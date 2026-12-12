-- Prove2me | solution 1 for NonlinearChoiDegreeD.am_gm_degree3_one_eighth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:16:17.368329+00:00
-- url     : https://prove2.me/submissions/ea8e6e45-7622-4d8f-8efc-4be8c9b6426e

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H
import Theorems.hex_05.hex_4d.Thm_NonlinearChoiDegreeD_am_gm_degree2_one_eighth

open NonlinearChoiDegreeD

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    8 * b * (a * a - b * b) ≤ (a + b) * (a + b) * (a + b) := by
  have h2 := am_gm_degree2_one_eighth a b ha hb
  have hab : 0 ≤ a + b := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right h2 hab
  grind
