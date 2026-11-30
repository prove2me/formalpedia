-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1312
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T07:20:42.9168+00:00
-- url     : https://prove2.me/submissions/8bd78af0-22d9-4bea-bf7d-16ecb7b192a3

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

lemma degreeUnionBranch62_1312_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 32 4 degreeUnionState62_1312 [4,12,14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1312_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1312_oai
