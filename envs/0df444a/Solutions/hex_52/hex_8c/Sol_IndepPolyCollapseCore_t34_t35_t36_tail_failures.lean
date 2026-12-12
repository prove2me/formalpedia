-- Prove2me | solution 1 for IndepPolyCollapseCore.t34_t35_t36_tail_failures
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:11:56.241253+00:00
-- url     : https://prove2.me/submissions/68281adf-5904-4ecf-b95d-1db51fa96a1c

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution :
    coeffAt (polyTkm 3 4) 15 = 1 ∧
    coeffAt (polyTkm 3 4) 14 = 60 ∧
    coeffAt (polyTkm 3 4) 13 = 5410 ∧
    isLogConcave (polyTkm 3 4) = false ∧
    isLogConcave (polyTkm 3 5) = false ∧
    isLogConcave (polyTkm 3 6) = false ∧
    isLogConcave (polyTkm 4 4) = false ∧
    isLogConcave (polyTkm 5 4) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
