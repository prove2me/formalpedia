-- Prove2me | solution 1 for QuantumSchrijver.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:41:52.780792+00:00
-- url     : https://prove2.me/submissions/69f5c771-0e1e-4d9b-8dc7-dd73023603e6

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (x : Int) : 0 ≤ x * x := mul_self_nonneg x
