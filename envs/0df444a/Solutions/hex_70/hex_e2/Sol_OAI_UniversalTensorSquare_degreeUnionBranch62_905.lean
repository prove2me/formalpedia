-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_905
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T13:20:20.166494+00:00
-- url     : https://prove2.me/submissions/14a8679f-e308-4653-b207-257c67b9ec45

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

lemma degreeUnionBranch62_905_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 31 6 degreeUnionState62_905 [6,11,14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_905_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_905_oai
