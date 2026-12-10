-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t07_n5_l3_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:11:58.037261+00:00
-- url     : https://prove2.me/submissions/a75c7031-e0bd-4fc4-9a04-6c6b8bdc7c91

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution :
    distUnitExp 5 = 12 ∧ distMidExp 5 = 12 ∧ distTopFactor 5 = 36 ∧
    (9 + 3 + 5 + 7 + 1 : Nat) = 25 ∧
    (11 + 1 + 3 + 9 + 1 : Nat) = 25 := by decide
