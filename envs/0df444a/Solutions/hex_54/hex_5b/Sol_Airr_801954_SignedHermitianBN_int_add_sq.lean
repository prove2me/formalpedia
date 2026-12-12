-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.int_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:03:21.972476+00:00
-- url     : https://prove2.me/submissions/f39d096c-d597-40df-8ccb-fd585b1fbad7

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  ring
