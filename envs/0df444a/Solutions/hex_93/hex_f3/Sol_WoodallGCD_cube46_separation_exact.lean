-- Prove2me | solution 1 for WoodallGCD.cube46_separation_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:52:59.38636+00:00
-- url     : https://prove2.me/submissions/2130f819-e234-41d2-bebc-2259ca261dd2

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution :
    let D : List Int := [1, 1, 0, 1, 0, 1, 1, 1]
    let edgeCost : Int := 1 + 3
    let sinkTerm : Int := 1*0 + 1*1 + 0*1 + 1*2 + 0*1 + 1*2 + 1*2 + 1*3
    let srcColTerm : Int := 3 + 1 + 3 + 1 + 4 + 4 + 2
    let phiCube : Int := edgeCost + sinkTerm - srcColTerm
    (D.foldl (· + ·) 0 = 6) ∧
    (0 + 0 + 0 + 0 + 1 + 2 + 2 + 1 = (6 : Int)) ∧
    (0 + 0 + 1 + 2 + 0 + 0 + 2 + 1 = (6 : Int)) ∧
    (0 + 3 + 0 + 1 + 0 + 2 + 0 + 0 = (6 : Int)) ∧
    (4 + 2 + 0 + 0 + 0 + 0 + 0 + 0 = (6 : Int)) ∧
    ((2+1+1) - (1+3) = 4 - 4*1) ∧
    ((2+1) - 2 = 5 - 4*1) ∧
    ((1+1) - 1 = 1 - 4*0) ∧
    (2 - (2+1) = 3 - 4*1) ∧
    ((1+1) - 1 = 1 - 4*0) ∧
    (2 - (1+1) = 4 - 4*1) ∧
    ((1+1) - (1+1) = 4 - 4*1) ∧
    (3 - (2+2+1) = 2 - 4*1) ∧
    phiCube = -4 ∧
    phiCube < phiZChain 4 6 := by decide
