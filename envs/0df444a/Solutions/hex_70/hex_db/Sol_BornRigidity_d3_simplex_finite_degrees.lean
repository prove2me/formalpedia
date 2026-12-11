-- Prove2me | solution 1 for BornRigidity.d3_simplex_finite_degrees
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:36:21.914725+00:00
-- url     : https://prove2.me/submissions/ccc2826f-6f44-4974-936c-46d7b50ee76a

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution :
    let gs := gSimp3Seq 13
    let target := qNorm 77 45
    listGetQ gs 0 == qOfNat 9 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 4 == target ∧
    (List.range 12).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by
  decide
