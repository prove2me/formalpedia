-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_327
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T09:07:49.929367+00:00
-- url     : https://prove2.me/submissions/b0b643b7-c24d-44e0-8740-8865c8af3931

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

lemma degreeUnionBranch62_327_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 21 9 degreeUnionState62_327 [9,9,10,13] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_327_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_327_oai
