-- Prove2me | solution 1 for ZNReflectionPositivity.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:22:26.994156+00:00
-- url     : https://prove2.me/submissions/edfe6507-0389-4cc2-910a-6cfc33d21858

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hn hn
    have heq : (-z) * (-z) = z * z := by grind
    omega
