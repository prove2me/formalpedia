-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm31_optimal_biclique_dominates_star_all_t_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:02:47.147179+00:00
-- url     : https://prove2.me/submissions/66714b8a-1fc8-440d-a504-73bafcba9ff4

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (t : Int) (ht : t ≥ 2) :
    4 * t * t * t > (3 * t - 1) * (3 * t - 1) := by
  have hdiff : 4 * t * t * t - (3 * t - 1) * (3 * t - 1)
      = (t - 2) * (4 * t * t - t + 4) + 7 := by grind
  have ht2 : t * t ≥ 4 := Int.mul_le_mul ht ht (by omega) (by omega)
  have hfac : 4 * t * t - t + 4 ≥ 0 := by
    have : 4 * t * t - t = t * (4 * t - 1) := by grind
    have hpos : t * (4 * t - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  have hprod : (t - 2) * (4 * t * t - t + 4) ≥ 0 := Int.mul_nonneg (by omega) hfac
  omega
