-- Prove2me | solution 1 for WeightedUnionClosed.witness_n190_L2_beats_boppana
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:43:00.133313+00:00
-- url     : https://prove2.me/submissions/9339fe55-12e4-46e7-9029-89bb2e4b214a

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution :
    let base := 2 ^ 4 + 1
    let sizeF1 := base ^ 38 - 1 + 2 ^ (38 * 4) - 1
    let cntX := base ^ 37 + 2 ^ (38 * 4) - 1
    let cntY := (2 ^ 3 + 1) * base ^ 37 + 2 ^ (38 * 4 - 1) - 1
    let c2 := cntY - cntX
    let W := sizeF1 + c2
    cntX + c2 = cntY ∧ 2 * cntY < 3 * W ∧
    5 * (W * W) < (3 * W - 2 * cntY) * (3 * W - 2 * cntY) := by
  decide
