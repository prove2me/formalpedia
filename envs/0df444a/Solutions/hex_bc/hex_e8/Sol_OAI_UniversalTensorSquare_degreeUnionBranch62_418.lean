-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_418
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T09:57:06.301747+00:00
-- url     : https://prove2.me/submissions/a0654fc6-1616-4dea-8bcf-6b3ee835e62c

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

lemma degreeUnionBranch62_418_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 25 7 degreeUnionState62_418 [7,8,8,14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_418_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_418_oai
