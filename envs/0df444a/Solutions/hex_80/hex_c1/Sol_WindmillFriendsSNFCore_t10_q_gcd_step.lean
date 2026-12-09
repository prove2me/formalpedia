-- Prove2me | solution 1 for WindmillFriendsSNFCore.t10_q_gcd_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:41:30.749467+00:00
-- url     : https://prove2.me/submissions/327bc072-52aa-425e-b7a8-01d2b56fcb88

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (m : Nat) (hm : m >= 2) :
    (2 * m - 1) - (m - 1) = m := by omega
