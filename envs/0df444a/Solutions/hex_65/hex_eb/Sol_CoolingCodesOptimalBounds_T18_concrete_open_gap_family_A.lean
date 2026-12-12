-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T18_concrete_open_gap_family_A
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:47:56.045249+00:00
-- url     : https://prove2.me/submissions/b98e0423-9771-417a-87ef-fcdeb7e7f9cb

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution :
    zClosedForm 11 16 = 2 ∧ 11 - 3 ≤ 15 ∧ 15 < (11 - 3) * ((11 - 2) / 3) - 1 ∧
    zClosedForm 12 18 = 2 ∧ 12 - 3 ≤ 17 ∧ 17 < (12 - 3) * ((12 - 2) / 3) - 1 ∧
    zClosedForm 14 22 = 2 ∧ 14 - 3 ≤ 21 ∧ 21 < (14 - 3) * ((14 - 2) / 3) - 1 ∧
    zClosedForm 14 33 = 3 ∧ 14 - 3 ≤ 32 ∧ 32 < (14 - 3) * ((14 - 2) / 3) - 1 := by
  decide
