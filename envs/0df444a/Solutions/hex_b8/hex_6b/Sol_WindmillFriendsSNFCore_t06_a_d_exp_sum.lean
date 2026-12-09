-- Prove2me | solution 1 for WindmillFriendsSNFCore.t06_a_d_exp_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:40:34.783288+00:00
-- url     : https://prove2.me/submissions/7aa31f5d-e4ab-40d4-91ad-bc0616e7ad05

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (t m : Nat) (ht : t >= 2) (hm : m >= 1) :
    (t * m - t + 2) + (t - 2) + 1 = windOrder t m := by
  have h1 : t * m >= t := by
    calc t * m >= t * 1 := Nat.mul_le_mul_left t hm
      _ = t := Nat.mul_one t
  unfold windOrder
  omega
