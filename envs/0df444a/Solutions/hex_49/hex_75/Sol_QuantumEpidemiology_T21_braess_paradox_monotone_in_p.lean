-- Prove2me | solution 1 for QuantumEpidemiology.T21_braess_paradox_monotone_in_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:25:49.544101+00:00
-- url     : https://prove2.me/submissions/4d08fd4a-d743-456c-a60a-316b6e5bc925

import Theorems.hex_62.hex_aa.Thm_QuantumEpidemiology_diff_sq
import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int

open QuantumEpidemiology

theorem solution (q1 q2 D : Int)
    (_hD : 0 < D) (_hq2 : 0 ≤ q2) (hlt : q2 < q1) (hq1 : q1 ≤ D) :
    4 * (D - q1) * (D - q1) < 4 * (D - q2) * (D - q2) := by
  have hd : (D - q2) * (D - q2) - (D - q1) * (D - q1) = (q1 - q2) * (2 * D - q1 - q2) := by
    rw [diff_sq (D - q2) (D - q1)]
    have s1 : (D - q2) - (D - q1) = q1 - q2 := by omega
    have s2 : (D - q2) + (D - q1) = 2 * D - q1 - q2 := by omega
    rw [s1, s2]
  have hp : 0 < (q1 - q2) * (2 * D - q1 - q2) := mul_pos_int (by omega) (by omega)
  have h4 : 0 < 4 * ((D - q2) * (D - q2) - (D - q1) * (D - q1)) := by
    rw [hd]; exact mul_pos_int (by omega) hp
  rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc] at h4
  omega
