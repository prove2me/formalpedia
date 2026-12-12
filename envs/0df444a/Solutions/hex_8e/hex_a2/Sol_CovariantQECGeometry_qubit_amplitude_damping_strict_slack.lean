-- Prove2me | solution 1 for CovariantQECGeometry.qubit_amplitude_damping_strict_slack
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:56:31.503124+00:00
-- url     : https://prove2.me/submissions/bb7bfb37-4b9f-450e-bed9-f621cc009dd5

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (a b : Int) (ha : 0 < a) (hab : a < b) :
    4 * b ^ 2 - (b + a) ^ 2 = (b - a) * (3 * b + a)
    ∧ ((b ^ 2 - a ^ 2) - (b - a) ^ 2) ^ 2 = 4 * a ^ 2 * (b - a) ^ 2
    ∧ 0 < 4 * a ^ 2 * (b - a) ^ 2 := by
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hba2 : 0 < (b - a) * (b - a) := Int.mul_pos (by omega) (by omega)
  have hprod : 0 < (a * a) * ((b - a) * (b - a)) := Int.mul_pos ha2 hba2
  refine ⟨by grind, by grind, by grind⟩
