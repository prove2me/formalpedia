-- Prove2me | solution 1 for CrissCrossDeletion.T10_tier_s_strictly_shrinks_bad_penalty
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:31:01.392858+00:00
-- url     : https://prove2.me/submissions/81eb525e-0145-4639-b009-846620a62bf1

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (mn s : Nat) (hs : 2 ≤ s) (hsmn : s < mn) :
    mn - s < (mn - 1) * s := by
  have h1 : 2 * (mn - 1) ≤ s * (mn - 1) := Nat.mul_le_mul_right (mn - 1) hs
  rw [Nat.mul_comm s (mn - 1)] at h1
  omega
