-- Prove2me | solution 2 for SpatialZ2GibbsBridgeV2.cert_odd_N_counterexample_rational
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:58:32.484435+00:00
-- url     : https://prove2.me/submissions/116492b5-c1af-4835-a57d-c325f0b2a547

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution :
    let epsDen : Int := 1000000
    let deltaDen : Int := 1000
    let K := oddWitnessKernel 1 epsDen
    let s := oddWitnessDressing 1 deltaDen
    let A := oddWitnessObs 1 deltaDen
    let u := mulVec s A
    let c0Sq : Int := (1 + deltaDen) * (1 + deltaDen)
    let z1 := dot 2 s (matPowVec 2 K 1 s)
    let z2 := dot 2 s (matPowVec 2 K 2 s)
    let negE1Num := -(dot 2 u (matPowVec 2 K 1 u))
    (1000 * epsDen * c0Sq > 250375 * 2 * z1) ∧
    (1000 * epsDen * c0Sq < 250376 * 2 * z1) ∧
    (negE1Num > 0) ∧
    (2 * z2 ≥ c0Sq * epsDen * epsDen) := by
  decide
