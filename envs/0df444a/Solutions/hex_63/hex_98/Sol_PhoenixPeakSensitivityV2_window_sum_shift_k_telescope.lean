-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.window_sum_shift_k_telescope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:45:25.341912+00:00
-- url     : https://prove2.me/submissions/29d55b42-4910-42b7-9bd5-888b459ece7b

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_0c.hex_bb.Thm_PhoenixPeakSensitivityV2_window_sum_shift_one_telescope

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t W k : Nat) :
    windowSum p (t + k) W - windowSum p t W = windowSum p (t + W) k - windowSum p t k := by
  induction k with
  | zero => simp [windowSum]
  | succ k ih =>
    have h1 := window_sum_shift_one_telescope p (t + k) W
    have hidx1 : t + k + 1 = t + (k + 1) := by omega
    have hidx2 : t + k + W = t + W + k := by omega
    rw [hidx1, hidx2] at h1
    simp only [windowSum]
    omega
