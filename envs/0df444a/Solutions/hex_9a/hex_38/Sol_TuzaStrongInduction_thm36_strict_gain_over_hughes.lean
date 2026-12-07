-- Prove2me | solution 1 for TuzaStrongInduction.thm36_strict_gain_over_hughes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:46:59.567936+00:00
-- url     : https://prove2.me/submissions/b8ac5729-ede4-406d-adee-56d2e0f07bab

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution :
    -- 81/29 - 1349/1000000 = 80960879 / 29000000
    -- Check 72 * 80960879 > 29000000 * (439 - sqrt(56641))
    -- <=> (29000000 * 439 - 72 * 80960879)^2 < 29000000^2 * 56641
    (29000000 * 439 - 72 * 80960879) > 0 ∧
    (29000000 * 439 - 72 * 80960879) * (29000000 * 439 - 72 * 80960879) <
      (29000000 : Int) * 29000000 * D := by
  decide
