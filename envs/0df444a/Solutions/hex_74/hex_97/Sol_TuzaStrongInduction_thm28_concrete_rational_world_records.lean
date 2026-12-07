-- Prove2me | solution 1 for TuzaStrongInduction.thm28_concrete_rational_world_records
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:43:37.630035+00:00
-- url     : https://prove2.me/submissions/120fa9d5-ea27-42e7-8551-209056c74f60

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution :
    -- 349/125 = 2.792 satisfies all hypotheses of thm27
    (0 < (125 : Int) ∧ (2 : Int) * 125 ≤ 349 ∧ (3 : Int) * 349 < 20 * 125 ∧
      (36 : Int) * 349 * 349 - 439 * 349 * 125 + 945 * 125 * 125 ≤ 0) ∧
    -- 1287/461 satisfies all hypotheses of thm27
    (0 < (461 : Int) ∧ (2 : Int) * 461 ≤ 1287 ∧ (3 : Int) * 1287 < 20 * 461 ∧
      (36 : Int) * 1287 * 1287 - 439 * 1287 * 461 + 945 * 461 * 461 ≤ 0) ∧
    -- 2641/946 satisfies all hypotheses of thm27
    (0 < (946 : Int) ∧ (2 : Int) * 946 ≤ 2641 ∧ (3 : Int) * 2641 < 20 * 946 ∧
      (36 : Int) * 2641 * 2641 - 439 * 2641 * 946 + 945 * 946 * 946 ≤ 0) := by
  decide
