-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.int_mul4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:03:20.287567+00:00
-- url     : https://prove2.me/submissions/7fa3d275-99d5-4197-89b8-297d90e4c6de

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  ring
