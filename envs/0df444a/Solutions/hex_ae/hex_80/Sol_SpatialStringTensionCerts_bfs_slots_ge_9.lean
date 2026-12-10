-- Prove2me | solution 1 for SpatialStringTensionCerts.bfs_slots_ge_9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:06:04.236966+00:00
-- url     : https://prove2.me/submissions/1c5a3393-ec3e-453d-82d4-c31c4175a0f1

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution (ds : Nat) (hds : 3 ≤ ds) : 9 ≤ bfsSlots ds := by
  have h6 : 6 ≤ 2 * ds := Nat.mul_le_mul_left 2 hds
  have h3 : 3 ≤ 2 * ds - 3 := Nat.sub_le_sub_right h6 3
  exact Nat.mul_le_mul_left 3 h3
