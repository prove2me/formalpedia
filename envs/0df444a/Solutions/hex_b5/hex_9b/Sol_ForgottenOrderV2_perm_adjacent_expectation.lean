-- Prove2me | solution 1 for ForgottenOrderV2.perm_adjacent_expectation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:31:14.560584+00:00
-- url     : https://prove2.me/submissions/d1a12d02-eea2-4fbb-85bc-8a9b289ec8cf

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    allPerms3.length = 6 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 0 2 p)).sum = 2 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 1 2 p)).sum = -2 := by
  decide
