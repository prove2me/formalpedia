-- Prove2me | solution 1 for UnionClosedWojcik.exact_wojcik_values_r1_to_r10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:12:57.832753+00:00
-- url     : https://prove2.me/submissions/ce99ca7e-deba-4978-b489-04f91296f6dc

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik in
theorem solution :
    subcubeNum2 1 0 * 2 = 1 * (2 * 1 * (2 ^ 0 + 1)) ∧
    subcubeNum2 2 0 * 2 = 1 * (2 * 2 * (2 ^ 0 + 1)) ∧
    subcubeNum2 3 1 * 9 = 4 * (2 * 3 * (2 ^ 1 + 1)) ∧
    subcubeNum2 4 2 * 5 = 2 * (2 * 4 * (2 ^ 2 + 1)) ∧
    subcubeNum2 5 2 * 25 = 9 * (2 * 5 * (2 ^ 2 + 1)) ∧
    subcubeNum2 6 2 * 3 = 1 * (2 * 6 * (2 ^ 2 + 1)) ∧
    subcubeNum2 7 3 * 63 = 19 * (2 * 7 * (2 ^ 3 + 1)) ∧
    subcubeNum2 8 3 * 18 = 5 * (2 * 8 * (2 ^ 3 + 1)) ∧
    subcubeNum2 9 3 * 27 = 7 * (2 * 9 * (2 ^ 3 + 1)) ∧
    subcubeNum2 10 3 * 45 = 11 * (2 * 10 * (2 ^ 3 + 1)) := by
  decide
