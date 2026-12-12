-- Prove2me | solution 1 for ForgottenOrderV2.iabs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:28:29.469943+00:00
-- url     : https://prove2.me/submissions/42e62b73-ab9d-4233-b4f6-b2985e4f3cf1

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (x : Int) : 0 ≤ ForgottenOrderV2.iabs x := by
  unfold ForgottenOrderV2.iabs; split <;> omega
