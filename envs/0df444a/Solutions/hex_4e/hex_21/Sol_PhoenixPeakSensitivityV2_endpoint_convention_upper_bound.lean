-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.endpoint_convention_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:45:41.966869+00:00
-- url     : https://prove2.me/submissions/1fab4716-98ac-425a-96ed-fa41bc0918a1

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_bb.hex_ed.Thm_PhoenixPeakSensitivityV2_iabs_le_iff
import Theorems.hex_0c.hex_bb.Thm_PhoenixPeakSensitivityV2_window_sum_shift_one_telescope

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (lo hi : Int)
    (hbd : ∀ i, lo ≤ p i ∧ p i ≤ hi) (t W : Nat) :
    iabs (windowSum p (t + 1) W - windowSum p t W) ≤ hi - lo := by
  rw [window_sum_shift_one_telescope]
  have h1 := hbd (t + W)
  have h2 := hbd t
  rw [iabs_le_iff]
  omega
