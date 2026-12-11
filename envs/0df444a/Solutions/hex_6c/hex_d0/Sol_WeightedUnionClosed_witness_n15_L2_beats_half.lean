-- Prove2me | solution 1 for WeightedUnionClosed.witness_n15_L2_beats_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:42:43.36954+00:00
-- url     : https://prove2.me/submissions/fb4e1f11-a1cb-4538-840b-1e1f8f49cbf2

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution :
    let sizeF1 := (2 ^ 2 + 1) ^ 5 - 1 + 2 ^ 10 - 1
    let cntX := (2 ^ 2 + 1) ^ 4 + 2 ^ 10 - 1
    let cntY := (2 ^ 1 + 1) * (2 ^ 2 + 1) ^ 4 + 2 ^ 9 - 1
    let c2 := cntY - cntX
    let W := sizeF1 + c2
    sizeF1 = 4147 ∧ cntX = 1648 ∧ cntY = 2386 ∧ c2 = 738 ∧ W = 4885 ∧
    cntX + c2 = cntY ∧ 2 * cntY < W := by
  decide
