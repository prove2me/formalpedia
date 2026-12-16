-- Prove2me | solution 1 for PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd_pos_p2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:38:15.844923+00:00
-- url     : https://prove2.me/submissions/9295bcbe-ba68-43ce-8c9a-9ad92c4e1db6

import Mathlib
import Theorems.hex_e9.hex_0b.Thm_PrescribedPointCount_exists_isElliptic_trace_eq_of_not_dvd_pos_p2_t1
open PrescribedPointCount

theorem solution (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : t ^ 2 ≤ 4 * (p : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) (hpos : 0 < t) (hp2 : p = 2) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
  have htlt3 : t < 3 := by
    by_contra hlt
    have hge : (3 : ℤ) ≤ t := by omega
    have hsq : (3 : ℤ) * 3 ≤ t * t := by nlinarith
    nlinarith [ht]
  have htne2 : t ≠ 2 := by
    intro h2
    apply hpt
    rw [h2, hp2]
    norm_num
  have ht1 : t = 1 := by omega
  rw [ht1, hp2]
  exact exists_isElliptic_trace_eq_of_not_dvd_pos_p2_t1
