-- Prove2me | solution 2 for ForgottenOrderV2.qutrit_tax_eq_three_halves_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:31:43.558066+00:00
-- url     : https://prove2.me/submissions/b31dd7ff-cada-4cc1-816f-aea1a36d2f8f

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    (2 * ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2) = 3 * (iabs l1 + iabs l2 + iabs l3)) ↔
      (l1 = l2 ∨ l2 = l3) := by
  unfold iabs
  constructor
  · intro h
    split at h <;> split at h <;> split at h <;> omega
  · intro h
    rcases h with rfl | rfl <;> (split <;> split <;> omega)
