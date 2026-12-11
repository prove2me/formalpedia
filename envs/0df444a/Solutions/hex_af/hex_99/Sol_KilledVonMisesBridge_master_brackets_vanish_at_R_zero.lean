-- Prove2me | solution 1 for KilledVonMisesBridge.master_brackets_vanish_at_R_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:08:54.249957+00:00
-- url     : https://prove2.me/submissions/81f2ef80-3ac5-41a1-a8a6-42c406c1f647

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (C : Rat) :
    let N := fun cs ss ca => C * (2 * cs * cs - 1) + ca * (C * cs - ss * ss)
    let D := fun cs ca => cs + ca
    (N (-1) 0 1 = 0 ∧ D (-1) 1 = 0) ∧
    (N 1 0 (-1) = 0 ∧ D 1 (-1) = 0) := by
  grind
