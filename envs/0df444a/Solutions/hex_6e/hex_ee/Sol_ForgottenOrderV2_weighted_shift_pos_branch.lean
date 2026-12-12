-- Prove2me | solution 1 for ForgottenOrderV2.weighted_shift_pos_branch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:30:00.794741+00:00
-- url     : https://prove2.me/submissions/60d68df7-b2b2-4f92-b890-075c248397e7

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 a2 b2 : Int)
    (htr : l1 + l2 + l3 = 0) (ha : a2 = 2 * l2) (hb : b2 = -2 * l3) :
    (b2 - a2) = 2 * l1 ∧ a2 = 2 * l2 ∧ (-b2) = 2 * l3 ∧ a2 + b2 = 2 * (l2 - l3) := by
  omega
