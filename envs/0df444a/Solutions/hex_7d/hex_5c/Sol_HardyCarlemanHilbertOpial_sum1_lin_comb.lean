-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_lin_comb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:45:57.018077+00:00
-- url     : https://prove2.me/submissions/b6349567-d488-4d2b-a43b-912c917c1923

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (c1 c2 : Int) (f g : Nat → Int) :
    ∀ M : Nat, sum1 (fun k => c1 * f k - c2 * g k) M = c1 * sum1 f M - c2 * sum1 g M := by
  intro M
  induction M with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1, ih]; ring
