-- Prove2me | solution 1 for CliffordSchurWeyl.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:29:45.56036+00:00
-- url     : https://prove2.me/submissions/ce86658e-00d7-4606-8f7d-eed3a18a1613

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (t : Int) : 0 ≤ t * t := by
  cases Int.le_total 0 t with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -t := Int.neg_nonneg_of_nonpos h
    have heq : t * t = (-t) * (-t) := by
      rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg
