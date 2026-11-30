-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch39_212
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T01:55:41.080259+00:00
-- url     : https://prove2.me/submissions/3328e785-d92e-45e1-af09-7afbc39263b2

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves39
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 39. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch39_212_oai : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 13 26 degreeUnionState39_212 [26] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch39_212_oai := @OAI.UniversalTensorSquare.degreeUnionBranch39_212_oai
