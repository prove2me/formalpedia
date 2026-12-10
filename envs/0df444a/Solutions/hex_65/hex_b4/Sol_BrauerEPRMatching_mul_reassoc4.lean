-- Prove2me | solution 1 for BrauerEPRMatching.mul_reassoc4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:49:52.185921+00:00
-- url     : https://prove2.me/submissions/b58cec39-a1cd-46f1-86cd-f731e414a131

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by ring
