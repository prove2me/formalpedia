-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddCommV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:08:09.82105+00:00
-- url     : https://prove2.me/submissions/348a2034-974d-48ff-9399-47a50540520d

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s t : NNReal) : s + t = t + s := by
  exact add_comm s t
