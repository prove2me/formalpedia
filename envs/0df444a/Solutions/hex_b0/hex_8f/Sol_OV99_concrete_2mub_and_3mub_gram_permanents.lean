-- Prove2me | solution 1 for OV99.concrete_2mub_and_3mub_gram_permanents
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:59:45.573472+00:00
-- url     : https://prove2.me/submissions/c97824d1-b0cb-4d37-8bdf-a1e5c386c3a7

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution :
    permMat (gramList mub2Spinors) = ⟨12, 0⟩ ∧
    permRyser (gramList mub2Spinors) = ⟨12, 0⟩ ∧
    sumPrincipalPerms (gramList mub2Spinors) = ⟨32, 0⟩ ∧
    sumPrincipalRyser (gramList mub2Spinors) = ⟨32, 0⟩ ∧
    permRyser (gramList mub3Spinors) = ⟨240, 0⟩ ∧
    sumPrincipalRyser (gramList mub3Spinors) = ⟨864, 0⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
