-- Prove2me | solution 1 for QuantumBiologicalClocks.T27_n3_symmetric_tridiag_ceiling_92_43
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:18:07.066563+00:00
-- url     : https://prove2.me/submissions/9e835999-785d-4db8-998f-c0c3525961f5

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution (x : Int) :
    92 * (44 * (x * x) - 2 * x + 1) - 43 * ((6 * x + 1) * (6 * x + 1))
      = (50 * x - 7) * (50 * x - 7) := by ring
