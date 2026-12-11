-- Prove2me | solution 1 for Conway99Terwilliger.srg99_multiplicities_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:17:42.440551+00:00
-- url     : https://prove2.me/submissions/b7c20ef5-8cdc-4d8a-9e60-c8b3a6433834

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW
import Theorems.hex_3f.hex_9c.Thm_Conway99Terwilliger_solve_3a_4b

open Conway99Terwilliger

theorem solution (f3 f4 : Nat)
    (hsum : 1 + f3 + f4 = 99)
    (htr : 14 + 3 * f3 = 4 * f4) :
    f3 = 54 ∧ f4 = 44 := by
  have hsum2 : f3 + f4 = 98 := by
    have h1 : 1 + (f3 + f4) = 1 + 98 := by rw [← Nat.add_assoc]; exact hsum
    exact Nat.add_left_cancel h1
  have heq : 3 * f3 + 14 = 4 * f4 := by rw [Nat.add_comm]; exact htr
  exact solve_3a_4b f3 f4 98 14 54 44 hsum2 heq rfl rfl
