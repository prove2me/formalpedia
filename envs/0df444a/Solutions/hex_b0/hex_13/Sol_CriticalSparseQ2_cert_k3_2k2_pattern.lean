-- Prove2me | solution 1 for CriticalSparseQ2.cert_k3_2k2_pattern
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:39:06.483412+00:00
-- url     : https://prove2.me/submissions/a06c533e-6196-4dce-bde0-8bc0f7295878

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.IntervalCases

open CriticalSparseQ2

theorem solution :
    ∀ i j, i < 7 → j < 7 → i ≠ j →
      (if isEdge_k3_2k2 i j then scaledInv 3 504 U_k3_2k2 i j = 0
       else scaledInv 3 504 U_k3_2k2 i j ≠ 0) := by
  intro i j hi hj hij
  interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide
