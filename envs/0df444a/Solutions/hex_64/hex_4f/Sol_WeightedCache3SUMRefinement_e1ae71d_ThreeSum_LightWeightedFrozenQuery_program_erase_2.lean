-- Prove2me | solution 2 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedFrozenQuery.program_erase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:15.996506+00:00
-- url     : https://prove2.me/submissions/c211aa43-45e6-4e31-bf40-e120b8563473

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_37.hex_3c.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Frozen
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedFrozenQuery
open Light
theorem solution : program[5]? = some (LightMaskErase.body 5) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
