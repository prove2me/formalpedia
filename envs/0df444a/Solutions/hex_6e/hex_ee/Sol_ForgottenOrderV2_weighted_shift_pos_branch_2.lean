-- Prove2me | solution 2 for ForgottenOrderV2.weighted_shift_pos_branch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:32:11.695043+00:00
-- url     : https://prove2.me/submissions/aef1a45e-7f2d-4679-ba9c-eb74a09bcfb7

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 a2 b2 : Int)
    (htr : l1 + l2 + l3 = 0) (ha : a2 = 2 * l2) (hb : b2 = -2 * l3) :
    (b2 - a2) = 2 * l1 ∧ a2 = 2 * l2 ∧ (-b2) = 2 * l3 ∧ a2 + b2 = 2 * (l2 - l3) := by
  omega
