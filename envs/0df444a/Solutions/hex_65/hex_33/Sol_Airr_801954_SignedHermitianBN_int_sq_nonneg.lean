-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:03:23.861493+00:00
-- url     : https://prove2.me/submissions/4ba3f5a6-7a84-4db2-adc7-7efd967c8344

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (x : Int) : 0 ≤ x * x := by
  exact mul_self_nonneg x
