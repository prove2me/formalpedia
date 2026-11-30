-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch35_101
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T01:32:24.924409+00:00
-- url     : https://prove2.me/submissions/52d834a9-139b-416b-9a89-100e02762060

import Mathlib
import Definitions.hex_0b.hex_7c.Def_OAIQ259US008
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves35
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 35. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch35_101_oai : checkRegionPrefixes (quickResidual 6 7 degreeQs35 degreeTree35) 8 1 34 degreeUnionState35_101 [34] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch35_101_oai := @OAI.UniversalTensorSquare.degreeUnionBranch35_101_oai
