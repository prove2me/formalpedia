-- Prove2me | solution 1 for ForgottenOrderV2.qutrit_tax_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:29:58.526344+00:00
-- url     : https://prove2.me/submissions/7ce38581-f642-4c95-a81f-6f133bcd2476

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    (iabs l1 + iabs l2 + iabs l3) ≤ (iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 ∧
    2 * ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2) ≤ 3 * (iabs l1 + iabs l2 + iabs l3) := by
  unfold iabs; repeat (split)
  all_goals omega
