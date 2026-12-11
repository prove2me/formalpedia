-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:29:48.831716+00:00
-- url     : https://prove2.me/submissions/5aeab3b0-bcbf-4e6b-ac47-25ee8ab06360

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by omega) (by omega)
    have heq : a * a = (-a) * (-a) := by grind
    omega
