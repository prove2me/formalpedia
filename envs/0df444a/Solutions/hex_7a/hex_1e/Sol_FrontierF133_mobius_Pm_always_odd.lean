-- Prove2me | solution 1 for FrontierF133.mobius_Pm_always_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:31:38.31814+00:00
-- url     : https://prove2.me/submissions/0c244180-0370-4013-95b7-515b961426ea

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (2 * (m * m) + 2 * m - 1) % 2 = 1 := by
  have h1 : 1 ≤ m * m := Nat.mul_le_mul hm hm
  omega
