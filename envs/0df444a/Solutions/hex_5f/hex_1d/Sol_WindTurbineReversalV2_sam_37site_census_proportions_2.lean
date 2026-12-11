-- Prove2me | solution 2 for WindTurbineReversalV2.sam_37site_census_proportions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:26:17.719876+00:00
-- url     : https://prove2.me/submissions/0fb3f8e5-6972-4d2d-a95c-ca21493ec418

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution :
    (37 * 8760 = 324120) ∧
    qLt ⟨493, 10000, by decide⟩ ⟨779, 15788, by decide⟩ ∧
    qLt ⟨779, 15788, by decide⟩ ⟨494, 10000, by decide⟩ ∧
    qLt ⟨783, 1000, by decide⟩ ⟨29, 37, by decide⟩ ∧
    qLt ⟨29, 37, by decide⟩ ⟨784, 1000, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
