-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.k_shift_span_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:46:15.104968+00:00
-- url     : https://prove2.me/submissions/5a1f1cde-ae41-4131-8b35-4be1b984c2ed

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_4e.hex_21.Thm_PhoenixPeakSensitivityV2_endpoint_convention_upper_bound
import Theorems.hex_56.hex_cf.Thm_PhoenixPeakSensitivityV2_iabs_tri

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (lo hi : Int)
    (hbd : ∀ i, lo ≤ p i ∧ p i ≤ hi) (t W k : Nat) :
    iabs (windowSum p (t + k) W - windowSum p t W) ≤ (k : Int) * (hi - lo) := by
  induction k with
  | zero =>
    simp [iabs]
  | succ k ih =>
    have hstep := endpoint_convention_upper_bound p lo hi hbd (t + k) W
    have hidx : t + k + 1 = t + (k + 1) := by omega
    rw [hidx] at hstep
    have hsplit : windowSum p (t + (k + 1)) W - windowSum p t W =
        (windowSum p (t + (k + 1)) W - windowSum p (t + k) W) +
        (windowSum p (t + k) W - windowSum p t W) := by omega
    rw [hsplit]
    have htri := iabs_tri (windowSum p (t + (k + 1)) W - windowSum p (t + k) W)
                          (windowSum p (t + k) W - windowSum p t W)
    have hcast : ((k + 1 : Nat) : Int) * (hi - lo) = (hi - lo) + (k : Int) * (hi - lo) := by grind
    omega
