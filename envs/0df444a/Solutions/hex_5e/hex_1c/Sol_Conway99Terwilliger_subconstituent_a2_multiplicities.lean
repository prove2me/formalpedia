-- Prove2me | solution 1 for Conway99Terwilliger.subconstituent_a2_multiplicities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:18:38.446414+00:00
-- url     : https://prove2.me/submissions/ca551249-e195-4e0d-ae8c-95cb81f739d2

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW
import Theorems.hex_3f.hex_9c.Thm_Conway99Terwilliger_solve_3a_4b

open Conway99Terwilliger

theorem solution (m3 m4 : Nat)
    (hdim : m3 + m4 = 70)
    (htr : 12 + 3 * m3 = 2 * 6 + 4 * m4) :
    m3 = 40 ∧ m4 = 30 := by
  have heq : 3 * m3 = 4 * m4 := by
    have h1 : 12 + 3 * m3 = 12 + 4 * m4 := htr
    exact Nat.add_left_cancel h1
  exact solve_3a_4b m3 m4 70 0 40 30 hdim heq rfl rfl
