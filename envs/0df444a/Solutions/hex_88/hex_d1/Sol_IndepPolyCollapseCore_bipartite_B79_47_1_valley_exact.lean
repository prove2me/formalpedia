-- Prove2me | solution 1 for IndepPolyCollapseCore.bipartite_B79_47_1_valley_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:13:20.789914+00:00
-- url     : https://prove2.me/submissions/79b2e85e-8387-418d-a155-dc7def8141c3

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution :
    coeffBipB1 79 47 58 < coeffBipB1 79 47 57 ∧
    coeffBipB1 79 47 58 < coeffBipB1 79 47 59 := by
  decide
