-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:58:41.001884+00:00
-- url     : https://prove2.me/submissions/ab0bea70-8994-4092-aaf8-cba961e1f9f1

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by omega) (by omega)
    have heq : a * a = (-a) * (-a) := by grind
    omega
