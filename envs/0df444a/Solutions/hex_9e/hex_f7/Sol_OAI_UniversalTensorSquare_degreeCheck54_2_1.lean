-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeCheck54_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T13:31:43.603978+00:00
-- url     : https://prove2.me/submissions/ca275c7c-c4d5-4ca7-a997-1302d36322ed

import Mathlib
import Definitions.hex_05.hex_6b.Def_OAIQ259US010
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_NumericalDegree54
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Numerical Degree 54. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeCheck54_2_1_oai :
    ∀ a ∈ List.range degreeRows54_0.length, ∀ c ∈ List.range degreeRows54_0.length,
      residualCheck 54 8 9 3 2 (a+1) (c+1) degreeRows54_0 degreeP54 := by
  decide +kernel

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeCheck54_2_1_oai := @OAI.UniversalTensorSquare.degreeCheck54_2_1_oai
