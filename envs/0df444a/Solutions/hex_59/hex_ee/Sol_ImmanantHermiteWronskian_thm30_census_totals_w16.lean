-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm30_census_totals_w16
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:39:44.933288+00:00
-- url     : https://prove2.me/submissions/03fdb8f3-d63b-44cc-b571-0ceec2ecb5e8

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution :
    1 + 2 + 3 + 5 + 7 + 11 + 15 + 22 + 30 + 42 + 56 + 77 + 101 + 135 + 176 + 231 = 914 ∧
    1 + 1 + 2 + 1 + 2 + 2 + 2 + 2 + 2 + 3 + 2 + 3 + 2 + 3 + 3 + 3 = 34 := by
  exact ⟨by omega, by omega⟩
