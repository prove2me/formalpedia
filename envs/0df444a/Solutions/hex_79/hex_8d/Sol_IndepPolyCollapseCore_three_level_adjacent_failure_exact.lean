-- Prove2me | solution 1 for IndepPolyCollapseCore.three_level_adjacent_failure_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:12:29.276534+00:00
-- url     : https://prove2.me/submissions/1104a0db-268f-4deb-a1b5-49e81f5c794b

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution :
    isUnimodal (polyT3Level 3 2 4) = true ∧
    isLogConcave (polyT3Level 3 2 4) = false ∧
    intBlt (coeffAt (polyT3Level 3 2 4) 28 * coeffAt (polyT3Level 3 2 4) 28)
      (coeffAt (polyT3Level 3 2 4) 27 * coeffAt (polyT3Level 3 2 4) 29) = true ∧
    intBlt (coeffAt (polyT3Level 3 2 4) 29 * coeffAt (polyT3Level 3 2 4) 29)
      (coeffAt (polyT3Level 3 2 4) 28 * coeffAt (polyT3Level 3 2 4) 30) = true :=
  ⟨rfl, rfl, rfl, rfl⟩
