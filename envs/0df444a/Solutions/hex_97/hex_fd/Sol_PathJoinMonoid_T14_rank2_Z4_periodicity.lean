-- Prove2me | solution 1 for PathJoinMonoid.T14_rank2_Z4_periodicity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:30:12.738925+00:00
-- url     : https://prove2.me/submissions/7a509054-1abe-424d-b476-667e227972cd

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨0, -1, 1, 0⟩ (k + 4) = mpow ⟨0, -1, 1, 0⟩ k := by
  simp [mpow, mul]
