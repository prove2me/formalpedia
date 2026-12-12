-- Prove2me | solution 1 for NonlinearChoiDegreeD.am_gm_degree4_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:16:34.109262+00:00
-- url     : https://prove2.me/submissions/ce017ddd-47b6-4a33-bbe7-02f93629df4a

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    256 * b * (a * a * a - b * b * b) ≤ 27 * (a + b) * (a + b) * (a + b) * (a + b) := by
  have hsq : 0 ≤ (a - 3 * b) * (a - 3 * b) := by
    by_cases h : 0 ≤ a - 3 * b
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(a - 3 * b) := by omega
      have hm : 0 ≤ (-(a - 3 * b)) * (-(a - 3 * b)) := Int.mul_nonneg h' h'
      grind
  have h_aa : 0 ≤ a * a := Int.mul_nonneg ha ha
  have h_ab : 0 ≤ a * b := Int.mul_nonneg ha hb
  have h_bb : 0 ≤ b * b := Int.mul_nonneg hb hb
  have h1 : 0 ≤ 27 * (a * a) + 14 * (a * b) + 3 * (b * b) := by omega
  have h2 : 0 ≤ (a - 3 * b) * (a - 3 * b) * (27 * (a * a) + 14 * (a * b) + 3 * (b * b)) :=
    Int.mul_nonneg hsq h1
  have h_b4 : 0 ≤ (b * b) * (b * b) := Int.mul_nonneg h_bb h_bb
  have hid :
      27 * (a + b) * (a + b) * (a + b) * (a + b) - 256 * b * (a * a * a - b * b * b) =
      (a - 3 * b) * (a - 3 * b) * (27 * (a * a) + 14 * (a * b) + 3 * (b * b)) +
      256 * ((b * b) * (b * b)) := by
    grind
  omega
