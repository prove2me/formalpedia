-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_168
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T07:39:11.168599+00:00
-- url     : https://prove2.me/submissions/c209a494-1f97-4960-86e9-3d2b8b4cec4b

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

lemma degreeUnionBranch62_168_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 27 5 degreeUnionState62_168 [5,9,9,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_168_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_168_oai
