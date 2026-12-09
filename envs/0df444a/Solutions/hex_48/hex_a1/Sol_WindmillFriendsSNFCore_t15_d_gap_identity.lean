-- Prove2me | solution 1 for WindmillFriendsSNFCore.t15_d_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:42:48.239528+00:00
-- url     : https://prove2.me/submissions/08f0c132-1432-4f1d-8875-b61143be5928

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (t m : Nat) (hm : m >= 1) :
    (t * m) * (m + 1) - (t * m) * (m - 1) = 2 * (t * m) := by
  have h1 : (m + 1) - (m - 1) = 2 := by omega
  calc t * m * (m + 1) - t * m * (m - 1)
      = t * m * ((m + 1) - (m - 1)) := (Nat.mul_sub_left_distrib (t * m) (m + 1) (m - 1)).symm
    _ = t * m * 2 := by rw [h1]
    _ = 2 * (t * m) := Nat.mul_comm (t * m) 2
