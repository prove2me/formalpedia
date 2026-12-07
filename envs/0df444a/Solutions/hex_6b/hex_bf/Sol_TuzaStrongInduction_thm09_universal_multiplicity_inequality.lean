-- Prove2me | solution 1 for TuzaStrongInduction.thm09_universal_multiplicity_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:31:45.821489+00:00
-- url     : https://prove2.me/submissions/cba241a6-2e8b-4326-bbb0-a68ce29e62a0

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution (t : Nat) :
    4 * (2 ^ (2 * t)) ≤ 3 * t * (2 ^ (2 * t)) + 4 := by
  cases t with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      have h3 : 4 ≤ 3 * (m + 1 + 1) := by omega
      have hmul : 4 * (2 ^ (2 * (m + 1 + 1))) ≤ (3 * (m + 1 + 1)) * (2 ^ (2 * (m + 1 + 1))) :=
        Nat.mul_le_mul_right (2 ^ (2 * (m + 1 + 1))) h3
      omega
