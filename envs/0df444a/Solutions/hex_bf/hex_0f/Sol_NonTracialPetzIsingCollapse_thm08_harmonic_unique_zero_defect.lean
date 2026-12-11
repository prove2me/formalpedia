-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm08_harmonic_unique_zero_defect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:57:02.182452+00:00
-- url     : https://prove2.me/submissions/e83cd29a-3348-46ab-91a7-7a7f2222aa21

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d m : Int) :
    (m - 2 * a * (d - a)) * (m - 2 * a * (d - a)) = 0 ↔ m = 2 * a * (d - a) := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h0 <;> omega
  · intro h; subst h; simp
