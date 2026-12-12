-- Prove2me | solution 1 for ForgottenOrderV2.weighted_shift_neg_branch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:31:54.972575+00:00
-- url     : https://prove2.me/submissions/733fa592-1054-44d6-95bb-c7338e6780df

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 a2 b2 : Int)
    (htr : l1 + l2 + l3 = 0) (ha : a2 = 2 * l1) (hb : b2 = -2 * l2) :
    a2 = 2 * l1 ∧ (-b2) = 2 * l2 ∧ (b2 - a2) = 2 * l3 ∧ a2 + b2 = 2 * (l1 - l2) := by
  omega
