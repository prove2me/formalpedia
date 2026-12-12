-- Prove2me | solution 2 for ForgottenOrderV2.perm_adjacent_expectation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:34:42.147568+00:00
-- url     : https://prove2.me/submissions/4ab9ac15-86a2-4c1a-94f4-f2cb958bdbdb

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    allPerms3.length = 6 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 0 2 p)).sum = 2 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 1 2 p)).sum = -2 := by
  decide
