-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm24_balanced_biclique_beats_star_all_m_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:01:12.264877+00:00
-- url     : https://prove2.me/submissions/37a7841c-5da5-4fe4-9cff-6bcfd5ea2347

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (m : Int) (hm : m ≥ 2) :
    m * m * (m + 1) > 2 * m * m := by
  have hm2 : m * m > 0 := Int.mul_pos (by omega) (by omega)
  have hdiff : m * m * (m + 1) - 2 * m * m = m * m * (m - 1) := by grind
  have hpos : m * m * (m - 1) > 0 := Int.mul_pos hm2 (by omega)
  omega
