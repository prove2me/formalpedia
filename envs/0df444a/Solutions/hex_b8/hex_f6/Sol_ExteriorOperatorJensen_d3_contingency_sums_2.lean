-- Prove2me | solution 2 for ExteriorOperatorJensen.d3_contingency_sums
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:11:01.898434+00:00
-- url     : https://prove2.me/submissions/7d218e1e-2000-4bc0-a2d9-a30496c30c7a

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    (choose 1 0 ^ 3 + choose 1 1 ^ 3 = 2) ∧
    (choose 2 0 ^ 3 + choose 2 1 ^ 3 + choose 2 2 ^ 3 = 10) ∧
    (choose 3 0 ^ 3 + choose 3 1 ^ 3 + choose 3 2 ^ 3 + choose 3 3 ^ 3 = 56) := by
  decide
