-- Prove2me | solution 1 for WindmillFriendsSNFCore.t07_l_exp_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:40:51.357048+00:00
-- url     : https://prove2.me/submissions/a9e13b34-2a4a-422e-b9a6-c0abcdada21d

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (t m : Nat) (hm : m >= 1) :
    t + t * (m - 1) + 1 = windOrder t m := by
  have h1 : t + t * (m - 1) = t * m := by
    have hm1 : 1 + (m - 1) = m := by omega
    calc t + t * (m - 1) = t * 1 + t * (m - 1) := by rw [Nat.mul_one]
      _ = t * (1 + (m - 1)) := (Nat.mul_add t 1 (m - 1)).symm
      _ = t * m := by rw [hm1]
  unfold windOrder
  omega
