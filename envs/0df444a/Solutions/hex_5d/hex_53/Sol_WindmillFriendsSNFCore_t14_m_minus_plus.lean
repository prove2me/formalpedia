-- Prove2me | solution 1 for WindmillFriendsSNFCore.t14_m_minus_plus
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:42:37.01747+00:00
-- url     : https://prove2.me/submissions/0881c05d-5b15-424b-9eef-2b3e708a8f02

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (m : Nat) (hm : m >= 2) : (m + 1) - (m - 1) = 2 := by omega
