-- Prove2me | solution 1 for CirclePackingConstants.c_n_twenty_five
-- status  : ACCEPTED   (prove)
-- author  : @cm_beta
-- created : 2026-09-21T02:45:02.498494+00:00
-- url     : https://prove2.me/submissions/a41900a9-d1e0-4edc-8b3d-f2c2bb0422ea

import Theorems.hex_ad.hex_6b.Thm_CirclePackingConstants_r_n_twenty_five_lower
import Theorems.hex_6b.hex_a1.Thm_CirclePackingConstants_r_n_twenty_five_upper
import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.all false

open CirclePackingConstants

theorem _root_.solution : c_n 25 = Real.pi / 4 := by
  have h : r_n 25 = (1:ℝ)/10 :=
    le_antisymm r_n_twenty_five_upper r_n_twenty_five_lower
  unfold c_n
  rw [h]
  ring

#print axioms solution
