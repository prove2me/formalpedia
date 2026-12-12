-- Prove2me | solution 1 for ImmanantMatching.col1TopProd_telescope
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:52:30.920104+00:00
-- url     : https://prove2.me/submissions/366b67b3-0c39-4d57-99cc-09a13b4cdf91

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s w : Nat) :
    col1TopProd s (w + 1) * (2 * w + 1) = col1TopProd s w * (2 * w + 2 * s + 1) := by
  induction s with
  | zero => simp [col1TopProd]
  | succ s ih =>
    simp only [col1TopProd]
    have : col1TopProd s (w + 1) * (2 * (w + 1) + 2 * s + 1) * (2 * w + 1)
        = (col1TopProd s (w + 1) * (2 * w + 1)) * (2 * w + 2 * s + 3) := by ring
    rw [this, ih]; ring
