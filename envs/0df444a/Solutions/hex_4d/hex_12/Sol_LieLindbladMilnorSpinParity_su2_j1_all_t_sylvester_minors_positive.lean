-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.su2_j1_all_t_sylvester_minors_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:12:31.381183+00:00
-- url     : https://prove2.me/submissions/4e4f938f-431e-469c-9ef7-2949dc1a1b20

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30
import Theorems.hex_89.hex_36.Thm_LieLindbladMilnorSpinParity_sq_nonneg

open LieLindbladMilnorSpinParity

theorem solution (s r : Int) (hs : 0 ≤ s) (hr : 0 < r) :
    (0 < 88 * s * s - 113 * s * r + 88 * r * r) ∧
    (0 < 44 * s * s * s * s - 29 * s * s * s * r + 54 * s * s * r * r - 29 * s * r * r * r + 44 * r * r * r * r) ∧
    (0 < 8 * s * s - 7 * s * r + 44 * r * r) ∧
    (0 ≤ 256 * s * (s - r) * (s - r)) := by
  have hsr : 0 ≤ s * r := Int.mul_nonneg hs (by omega)
  have hr2 : 0 < r * r := Int.mul_pos hr hr
  have hs2 : 0 ≤ s * s := Int.mul_nonneg hs hs
  have hr4 : 0 < (r * r) * (r * r) := Int.mul_pos hr2 hr2
  have hs4 : 0 ≤ (s * s) * (s * s) := Int.mul_nonneg hs2 hs2
  have hs2r2 : 0 ≤ (s * s) * (r * r) := Int.mul_nonneg hs2 (by omega)
  have hsq1 := sq_nonneg (s - r)
  have hsq2 := sq_nonneg (4 * s - 2 * r)
  have hprod_sr : 0 ≤ (s * s + r * r) * ((s - r) * (s - r)) := Int.mul_nonneg (by omega) hsq1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : 88 * s * s - 113 * s * r + 88 * r * r = 88 * ((s - r) * (s - r)) + 63 * (s * r) := by grind
    have hpos_r2 : 0 < 88 * ((s - r) * (s - r)) + 63 * (s * r) := by
      by_cases hs0 : s = 0
      · subst hs0; have : 88 * ((0 - r) * (0 - r)) + 63 * (0 * r) = 88 * (r * r) := by grind
        omega
      · have hspos : 0 < s := by omega
        have hsrpos : 0 < s * r := Int.mul_pos hspos hr
        omega
    omega
  · have h2 : 2 * (44 * s * s * s * s - 29 * s * s * s * r + 54 * s * s * r * r - 29 * s * r * r * r + 44 * r * r * r * r) =
      29 * ((s * s + r * r) * ((s - r) * (s - r))) + 59 * ((s * s) * (s * s)) + 50 * ((s * s) * (r * r)) + 59 * ((r * r) * (r * r)) := by grind
    omega
  · have h2 : 2 * (8 * s * s - 7 * s * r + 44 * r * r) =
      (4 * s - 2 * r) * (4 * s - 2 * r) + 2 * (s * r) + 84 * (r * r) := by grind
    omega
  · have h4 : 256 * s * (s - r) * (s - r) = 256 * s * ((s - r) * (s - r)) := by grind
    have hnn : 0 ≤ (256 * s) * ((s - r) * (s - r)) := Int.mul_nonneg (by omega) hsq1
    omega
