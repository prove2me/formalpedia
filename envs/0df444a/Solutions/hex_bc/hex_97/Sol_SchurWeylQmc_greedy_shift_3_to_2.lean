-- Prove2me | solution 1 for SchurWeylQmc.greedy_shift_3_to_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:07:00.445015+00:00
-- url     : https://prove2.me/submissions/a54724fe-23f7-49d2-a491-039e403f8214

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (m1 m2 m3 t : Int) (hm : m2 ≥ m3) (ht : 0 ≤ t) :
    c2_3 m1 m2 m3 ≤ c2_3 m1 (m2 + t) (m3 - t) := by
  have hdiff : c2_3 m1 (m2 + t) (m3 - t) - c2_3 m1 m2 m3
      = 2 * t * (m2 - m3 + t + 1) := by
    unfold c2_3; grind
  have hpos : 0 ≤ 2 * t * (m2 - m3 + t + 1) :=
    Int.mul_nonneg (by omega) (by omega)
  omega
