-- Prove2me | solution 1 for FrontierF133.mobius_even_dist_factor_ge3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:30:04.467089+00:00
-- url     : https://prove2.me/submissions/f1e6f854-3d50-42f0-978c-e0f5162c9f5f

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (m : Nat) (hm : 1 ≤ m) :
    3 ≤ 2 * m * m + 2 * m - 1 := by
  have h1 : 1 ≤ m * m := Nat.mul_le_mul hm hm
  have h2 : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
  omega
