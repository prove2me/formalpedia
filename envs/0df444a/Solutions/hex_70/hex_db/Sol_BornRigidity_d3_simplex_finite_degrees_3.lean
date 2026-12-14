-- Prove2me | solution 3 for BornRigidity.d3_simplex_finite_degrees
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:19:00.953157+00:00
-- url     : https://prove2.me/submissions/c9c03de0-360c-4e55-af4b-a973b65671fb

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    let gs := gSimp3Seq 13
    let target := qNorm 77 45
    listGetQ gs 0 == qOfNat 9 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 4 == target ∧
    (List.range 12).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by
  first | rfl | decide
