-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.kn_square_energy_equality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:08:56.18399+00:00
-- url     : https://prove2.me/submissions/7eb5efc2-2136-4ccd-aa2b-c21fbe83f08c

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution (n : Int) :
    n * (n - 1) ^ 2 + n * (n - 1) = n ^ 2 * (n - 1) := by
  ring
