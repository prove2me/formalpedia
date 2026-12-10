-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.endpoint_le_pathTV
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:47:31.482986+00:00
-- url     : https://prove2.me/submissions/d58ccc14-ec03-4ff9-8c82-90d8be381cc5

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_b3.hex_00.Thm_PhoenixPeakSensitivityV2_pointwise_diff_le_pathTV
import Theorems.hex_0c.hex_bb.Thm_PhoenixPeakSensitivityV2_window_sum_shift_one_telescope

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t W : Nat) :
    iabs (windowSum p (t + 1) W - windowSum p t W) ≤ pathTV p t W := by
  rw [window_sum_shift_one_telescope]
  exact pointwise_diff_le_pathTV p t W
