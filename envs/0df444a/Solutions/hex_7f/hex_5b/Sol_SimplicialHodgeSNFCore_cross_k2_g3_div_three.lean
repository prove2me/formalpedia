-- Prove2me | solution 1 for SimplicialHodgeSNFCore.cross_k2_g3_div_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:13:23.305429+00:00
-- url     : https://prove2.me/submissions/801183c2-d1cc-4e61-9489-97916a1b27d2

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (s : Nat) : Nat.gcd 3 (2 * s) ∣ 3 :=
  Nat.gcd_dvd_left 3 (2 * s)
