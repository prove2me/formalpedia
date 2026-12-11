-- Prove2me | solution 1 for QuantumSchrijver.thm_n2_congruence_gap_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:42:58.590769+00:00
-- url     : https://prove2.me/submissions/e2241ffb-3901-423e-9072-de8aee973247

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (a b S : Int) (hsum : a + b = S) :
    a * (S - a) = b * (S - b) := by
  subst hsum; ring
