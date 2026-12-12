-- Prove2me | solution 1 for BealCycle20.x0_21_v13_j_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:09:34.438685+00:00
-- url     : https://prove2.me/submissions/2d182f00-553f-4fd3-9b23-c94afbcc5a07

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution (vz : Int) (hv : 0 ≤ vz) :
    ((225 : Int) ^ 3 - 3537 ^ 2 = 1728 * (-648) ∧
     (-1215 : Int) ^ 3 - 6561 ^ 2 = 1728 * (-1062882) ∧
     (4545 : Int) ^ 3 - 622431 ^ 2 = 1728 * (-169869312) ∧
     (465345 : Int) ^ 3 - 317440863 ^ 2 = 1728 * (-68024448) ∧
     (225 : Int) % 13 ≠ 0 ∧ (-1215 : Int) % 13 ≠ 0 ∧ (4545 : Int) % 13 ≠ 0 ∧ (465345 : Int) % 13 ≠ 0 ∧
     (-648 : Int) % 13 ≠ 0 ∧ (-1062882 : Int) % 13 ≠ 0 ∧ (-169869312 : Int) % 13 ≠ 0 ∧ (-68024448 : Int) % 13 ≠ 0) ∧
    (1 + 3 * vz ≥ 1 ∧ 2 + 3 * vz ≥ 2 ∧ 1 + 3 * vz ≠ 0 ∧ 2 + 3 * vz ≠ 0) := by
  exact ⟨by decide, by omega⟩
