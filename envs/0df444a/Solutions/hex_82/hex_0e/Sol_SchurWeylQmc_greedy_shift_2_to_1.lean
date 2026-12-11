-- Prove2me | solution 1 for SchurWeylQmc.greedy_shift_2_to_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:07:17.214217+00:00
-- url     : https://prove2.me/submissions/a1455558-0e72-45ee-9e8c-d8c54a8b2485

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (m1 m2 m3 t : Int) (hm : m1 ≥ m2) (ht : 0 ≤ t) :
    c2_3 m1 m2 m3 ≤ c2_3 (m1 + t) (m2 - t) m3 := by
  have hdiff : c2_3 (m1 + t) (m2 - t) m3 - c2_3 m1 m2 m3
      = 2 * t * (m1 - m2 + t + 1) := by
    unfold c2_3; grind
  have hpos : 0 ≤ 2 * t * (m1 - m2 + t + 1) :=
    Int.mul_nonneg (by omega) (by omega)
  omega
