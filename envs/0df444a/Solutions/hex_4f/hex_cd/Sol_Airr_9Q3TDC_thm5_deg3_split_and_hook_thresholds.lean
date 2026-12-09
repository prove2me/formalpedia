-- Prove2me | solution 1 for Airr_9Q3TDC.thm5_deg3_split_and_hook_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:25:11.658553+00:00
-- url     : https://prove2.me/submissions/7db0cad6-01fb-45c9-9a9d-7a55052aedbb

import Theorems.hex_1e.hex_70.Thm_Airr_9Q3TDC_lt_of_add_succ_z

open Airr_9Q3TDC

theorem solution :
    5 + 10 = 15 ∧ 3 * 4 < 14 ∧ 3 * 5 = 15 ∧ 2 * 6 < 14 := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · exact lt_of_add_succ_z (k := 1) rfl
  · exact lt_of_add_succ_z (k := 1) rfl
