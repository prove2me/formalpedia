-- Prove2me | solution 1 for GridRefinement.bound_thirty
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T14:49:40.781853+00:00
-- url     : https://prove2.me/submissions/dd1c5b6d-6f52-49bb-8972-f3682769b173

import Definitions.hex_33.hex_de.Def_USubmissionJointThirtyBound
set_option autoImplicit false
set_option maxHeartbeats 2000000

open GridRefinement in
theorem solution : Bound.{0} 30 := by
  refine ⟨6, 5, inferInstance, inferInstance, by decide, ?_⟩
  intro k F _ _ _ _ _ _
  exact JointThirty.grid_obstruction_of_generic_core JointThirty.exists_coreData_of_generalPosition
