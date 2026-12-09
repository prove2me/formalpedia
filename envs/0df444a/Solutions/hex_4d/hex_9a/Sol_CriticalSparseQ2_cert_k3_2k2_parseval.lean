-- Prove2me | solution 1 for CriticalSparseQ2.cert_k3_2k2_parseval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:36:43.18606+00:00
-- url     : https://prove2.me/submissions/dbd05b59-6ddc-4ff1-a5a1-a02b4293b28e

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

open CriticalSparseQ2

theorem solution :
    ∀ a b, a < 3 → b < 3 → colDot 7 U_k3_2k2 a b = 504 * delta a b := by
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> decide
