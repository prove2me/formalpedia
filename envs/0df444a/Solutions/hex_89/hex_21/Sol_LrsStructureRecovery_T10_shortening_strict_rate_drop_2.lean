-- Prove2me | solution 2 for LrsStructureRecovery.T10_shortening_strict_rate_drop
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:24:30.575631+00:00
-- url     : https://prove2.me/submissions/38909833-9a3f-482b-b219-bf6be47a4d17

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution (n k s : Nat) (hs : 0 < s) (hsk : s < k) (hkn : k < n) :
    (k - s) * n < k * (n - s) := by
  have h1 : (k - s) * n + s * n = k * n := by
    rw [← Nat.add_mul]
    have hks : k - s + s = k := by omega
    rw [hks]
  have h2 : k * (n - s) + k * s = k * n := by
    rw [← Nat.mul_add]
    have hns : n - s + s = n := by omega
    rw [hns]
  have h3 : k * s < s * n := by
    rw [Nat.mul_comm k s]
    exact Nat.mul_lt_mul_of_pos_left hkn hs
  omega
