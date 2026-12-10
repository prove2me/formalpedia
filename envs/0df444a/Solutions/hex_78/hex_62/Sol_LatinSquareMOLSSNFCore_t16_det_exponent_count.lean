-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t16_det_exponent_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:14:24.345793+00:00
-- url     : https://prove2.me/submissions/b6a0c218-8181-485d-97e9-bc4d20add400

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 2 ≤ n) :
    distMidExp n + 1 = netRank n := by
  unfold distMidExp netRank
  omega
