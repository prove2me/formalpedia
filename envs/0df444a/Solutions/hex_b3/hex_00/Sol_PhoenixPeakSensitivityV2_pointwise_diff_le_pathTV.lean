-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.pointwise_diff_le_pathTV
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:47:15.143327+00:00
-- url     : https://prove2.me/submissions/553d72e2-0e3f-497a-805b-3df8c3ff9dce

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_56.hex_cf.Thm_PhoenixPeakSensitivityV2_iabs_tri

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (x L : Nat) :
    iabs (p (x + L) - p x) ≤ pathTV p x L := by
  induction L with
  | zero => simp [pathTV, iabs]
  | succ L ih =>
    simp only [pathTV]
    have hsplit : p (x + (L + 1)) - p x = (p (x + L + 1) - p (x + L)) + (p (x + L) - p x) := by
      have hidx : x + (L + 1) = x + L + 1 := by omega
      rw [hidx]; omega
    rw [hsplit]
    have htri := iabs_tri (p (x + L + 1) - p (x + L)) (p (x + L) - p x)
    omega
