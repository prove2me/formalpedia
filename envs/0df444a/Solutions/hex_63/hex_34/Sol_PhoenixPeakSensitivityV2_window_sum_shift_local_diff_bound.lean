-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.window_sum_shift_local_diff_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:46:58.61643+00:00
-- url     : https://prove2.me/submissions/4f22fec1-750d-42e1-b9ea-6a2bfed9069a

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_56.hex_cf.Thm_PhoenixPeakSensitivityV2_iabs_tri

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t W k : Nat) :
    iabs (windowSum p (t + k) W - windowSum p t W) ≤ localShiftDiffSum p t k W := by
  induction W with
  | zero => simp [windowSum, localShiftDiffSum, iabs]
  | succ W ih =>
    simp only [windowSum, localShiftDiffSum]
    have hidx : t + k + W = t + W + k := by omega
    rw [hidx]
    have hsplit : (windowSum p (t + k) W + p (t + W + k)) - (windowSum p t W + p (t + W)) =
        (windowSum p (t + k) W - windowSum p t W) + (p (t + W + k) - p (t + W)) := by omega
    rw [hsplit]
    have htri := iabs_tri (windowSum p (t + k) W - windowSum p t W) (p (t + W + k) - p (t + W))
    omega
