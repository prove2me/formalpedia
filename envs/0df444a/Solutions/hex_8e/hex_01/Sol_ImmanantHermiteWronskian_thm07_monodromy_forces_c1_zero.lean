-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm07_monodromy_forces_c1_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:33:43.88934+00:00
-- url     : https://prove2.me/submissions/07055f9b-05e4-49f0-9d93-7af4d2def904

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (R : Nat) (c1 : Int) (hR : 0 < R)
    (heq : (R : Int) * c1 = 0) : c1 = 0 := by
  have hRne : (R : Int) ≠ 0 := by omega
  cases Int.mul_eq_zero.mp heq with
  | inl h => exact absurd h hRne
  | inr h => exact h
