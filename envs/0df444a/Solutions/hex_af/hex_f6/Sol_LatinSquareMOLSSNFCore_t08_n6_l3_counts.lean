-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t08_n6_l3_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:12:14.687464+00:00
-- url     : https://prove2.me/submissions/7052ba1d-4bdd-4b38-a961-63ff8774ac88

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution :
    distUnitExp 6 = 20 ∧ distMidExp 6 = 15 ∧ distTopFactor 6 = 55 ∧
    (12 + 1 + 2 + 6 + 2 + 2 + 10 + 1 : Nat) = 36 ∧
    (13 + 1 + 1 + 6 + 2 + 12 + 1 : Nat) = 36 := by decide
