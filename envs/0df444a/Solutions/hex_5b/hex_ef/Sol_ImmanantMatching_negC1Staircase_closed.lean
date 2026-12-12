-- Prove2me | solution 1 for ImmanantMatching.negC1Staircase_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:51:11.282782+00:00
-- url     : https://prove2.me/submissions/66164ea0-0556-4c5f-929a-598c441d1600

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s : Nat) : ∀ w : Nat,
    negC1Staircase s w = (w : Int) * (2 * (w : Int) + 2 * (s : Int) - 1) := by
  intro w
  induction w with
  | zero => simp [negC1Staircase]
  | succ w ih => rw [negC1Staircase, ih]; push_cast; ring
