-- Prove2me | solution 2 for ForgottenOrderV2.iabs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:30:13.06076+00:00
-- url     : https://prove2.me/submissions/3670120d-c077-491b-8104-f2779b149ab7

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  split <;> omega
