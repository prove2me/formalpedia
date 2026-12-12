-- Prove2me | solution 1 for CovariantQECGeometry.eastin_knill_strict_improvement_over_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:54:07.462816+00:00
-- url     : https://prove2.me/submissions/16efc671-dfaf-4a50-ba18-4ccdbd8876cf

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (a b : Int) (ha : 0 < a) (hab : a ≤ b) :
    0 < 2 * b ^ 2 - a ^ 2
    ∧ (2 * b ^ 2 - a ^ 2) ^ 2 - 4 * b ^ 2 * (b ^ 2 - a ^ 2) = a ^ 4
    ∧ 0 < a ^ 4 := by
  have hb : 0 < b := by omega
  have hab2 : a * a ≤ b * b := by
    have h1 : 0 ≤ (b - a) * (b + a) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hb2 : 0 < b * b := Int.mul_pos hb hb
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have ha4 : 0 < (a * a) * (a * a) := Int.mul_pos ha2 ha2
  refine ⟨by grind, by grind, by grind⟩
