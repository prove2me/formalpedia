-- Prove2me | solution 1 for ImmanantMatching.staircase_gamma_k_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:52:04.33725+00:00
-- url     : https://prove2.me/submissions/fc94edec-62a7-476b-881e-6c018dea4bff

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s w : Int) (k : Nat) :
    ffStep2 (2 * w) (k + 1) * ffStep2 (2 * w + 2 * s - 1) (k + 1) =
    ffStep2 (2 * w) k * ffStep2 (2 * w + 2 * s - 1) k *
      (2 * (w - k) * (2 * (w - k) + 2 * s - 1)) := by
  simp only [ffStep2]
  ring
