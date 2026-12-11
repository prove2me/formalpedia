-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:08:31.754365+00:00
-- url     : https://prove2.me/submissions/1e362186-5dcd-4b98-ad74-c2d809cf89ac

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by omega) (by omega)
    have heq : a * a = (-a) * (-a) := by grind
    omega
