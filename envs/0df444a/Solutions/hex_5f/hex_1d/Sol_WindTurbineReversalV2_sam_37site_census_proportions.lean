-- Prove2me | solution 1 for WindTurbineReversalV2.sam_37site_census_proportions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:25:59.507316+00:00
-- url     : https://prove2.me/submissions/d3cae8c2-4364-4340-b011-a5768d5a82d3

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution :
    (37 * 8760 = 324120) ∧
    qLt ⟨493, 10000, by decide⟩ ⟨779, 15788, by decide⟩ ∧
    qLt ⟨779, 15788, by decide⟩ ⟨494, 10000, by decide⟩ ∧
    qLt ⟨783, 1000, by decide⟩ ⟨29, 37, by decide⟩ ∧
    qLt ⟨29, 37, by decide⟩ ⟨784, 1000, by decide⟩ := by
  decide
