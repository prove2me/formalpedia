-- Prove2me | solution 2 for ForgottenOrderV2.qutrit_tax_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:31:15.420797+00:00
-- url     : https://prove2.me/submissions/4a5e31e9-a1f0-444b-8693-27192a656a9d

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    (iabs l1 + iabs l2 + iabs l3) ≤ (iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 ∧
    2 * ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2) ≤ 3 * (iabs l1 + iabs l2 + iabs l3) := by
  unfold iabs
  constructor
  · split <;> split <;> split <;> omega
  · split <;> split <;> split <;> omega
