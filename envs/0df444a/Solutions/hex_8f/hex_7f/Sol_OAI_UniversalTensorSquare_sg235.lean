-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg235
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-14T18:14:21.322433+00:00
-- url     : https://prove2.me/submissions/5911c0c8-96d9-4f25-8b12-035dcc4cef53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLocalLeaves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Local Leaves. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg235_oai : RowSquare [1,1,1,1,1,1,1,1] [8] := by
  exact rowSquare_trivial _ (by decide)

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg235_oai := @OAI.UniversalTensorSquare.sg235_oai
