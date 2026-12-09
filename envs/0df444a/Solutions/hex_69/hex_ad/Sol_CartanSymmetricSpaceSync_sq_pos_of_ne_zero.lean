-- Prove2me | solution 1 for CartanSymmetricSpaceSync.sq_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:35:56.289071+00:00
-- url     : https://prove2.me/submissions/6377a2b5-bf52-4a49-87f6-cbdf558292f2

import Theorems.hex_96.hex_ab.Thm_CartanSymmetricSpaceSync_sq_nonneg

open CartanSymmetricSpaceSync

theorem solution {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  have hle : 0 ≤ x * x := sq_nonneg x
  have hne : x * x ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hx h
  omega
