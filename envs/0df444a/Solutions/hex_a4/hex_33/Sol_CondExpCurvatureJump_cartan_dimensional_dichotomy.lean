-- Prove2me | solution 1 for CondExpCurvatureJump.cartan_dimensional_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:29:03.714311+00:00
-- url     : https://prove2.me/submissions/40cfa0d9-6970-40c8-87cc-127f3961a81b

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    ((-(2 - 2 : Int) = 0)) ∧
    (∀ d : Int, 3 ≤ d → -(d - 2) < 0 ∧ 0 < 2 * d) ∧
    (∀ d : Int, 2 ≤ d → -d < -(d - 2)) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro d hd; constructor <;> omega
  · intro d hd; omega
