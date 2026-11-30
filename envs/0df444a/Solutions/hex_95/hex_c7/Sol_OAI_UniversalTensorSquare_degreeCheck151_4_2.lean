-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeCheck151_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T04:08:52.480203+00:00
-- url     : https://prove2.me/submissions/f2fa8719-4cd5-419e-bd12-d2bf3bf44a7c

import Mathlib
import Definitions.hex_0b.hex_7c.Def_OAIQ259US008
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_NumericalDegree151
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Numerical Degree 151. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeCheck151_4_2_oai :
    ∀ a ∈ List.range degreeRows151_0.length, ∀ c ∈ List.range degreeRows151_0.length,
      residualCheck 151 14 23 5 3 (a+1) (c+1) degreeRows151_0 degreeP151 := by
  decide +kernel

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeCheck151_4_2_oai := @OAI.UniversalTensorSquare.degreeCheck151_4_2_oai
