-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch35_31
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T01:36:25.794562+00:00
-- url     : https://prove2.me/submissions/90d0c852-d5b6-4afb-a99a-820623c19674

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

lemma degreeUnionBranch35_31_oai : checkRegionPrefixes (quickResidual 6 7 degreeQs35 degreeTree35) 7 21 14 degreeUnionState35_31 [14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch35_31_oai := @OAI.UniversalTensorSquare.degreeUnionBranch35_31_oai
