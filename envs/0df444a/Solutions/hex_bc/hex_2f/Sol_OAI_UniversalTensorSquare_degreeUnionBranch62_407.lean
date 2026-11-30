-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_407
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T09:48:13.418175+00:00
-- url     : https://prove2.me/submissions/728e3d10-cc96-47cd-ba88-57e07fa11d25

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 62. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_407_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 35 5 degreeUnionState62_407 [5,8,14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_407_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_407_oai
