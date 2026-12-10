-- Prove2me | solution 1 for SinkhornTropicalCore.asymmetric_3cycle_exact_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:10:38.056557+00:00
-- url     : https://prove2.me/submissions/8f29acc2-0607-43d7-8225-d2e0dc265323

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (w1 w2 w3 : Int) :
    let W := w1 + w2 + w3
    let f1 : Int := 0
    let f2 : Int := W - 3 * w1
    let f3 : Int := 2 * W - 3 * w1 - 3 * w2
    3 * w1 - f1 + f2 = W ∧ 3 * w2 - f2 + f3 = W ∧ 3 * w3 - f3 + f1 = W := by
  dsimp only
  omega
