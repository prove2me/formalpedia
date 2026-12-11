-- Prove2me | solution 1 for QuantumBiologicalClocks.T33_threshold_ordering_cl_lt_tur
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:18:45.561698+00:00
-- url     : https://prove2.me/submissions/94d6914d-5153-4fbb-b19d-e64ccb31e439

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem solution (S : Int) (hS : 0 < S) :
    0 < S ∧ S < 5 * S := by omega
