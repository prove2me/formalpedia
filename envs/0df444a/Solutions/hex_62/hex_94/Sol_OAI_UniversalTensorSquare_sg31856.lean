-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg31856
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T01:00:44.507075+00:00
-- url     : https://prove2.me/submissions/63b4eee1-f13b-4dfd-8913-4c4930b01b23

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_91.Thm_OAI_UniversalTensorSquare_sg12702
import Theorems.hex_eb.hex_33.Thm_OAI_UniversalTensorSquare_sg5023

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes78
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 78. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg31856_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [14,6,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg5023 sg12702

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg31856_oai := @OAI.UniversalTensorSquare.sg31856_oai
