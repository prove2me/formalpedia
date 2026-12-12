-- Prove2me | solution 1 for ForgottenOrderV2.qutrit_tax_eq_three_halves_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:29:57.220909+00:00
-- url     : https://prove2.me/submissions/503be3df-d887-4bde-ba5a-eb39e899c02e

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    (2 * ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2) = 3 * (iabs l1 + iabs l2 + iabs l3)) ↔
      (l1 = l2 ∨ l2 = l3) := by
  unfold iabs; repeat (split)
  all_goals omega
