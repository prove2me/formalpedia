-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_165All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:42:51.887563+00:00
-- url     : https://prove2.me/submissions/649886fc-0c1b-446b-97c2-c40c4d19ef20

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_1d.hex_fc.Thm_OAI_UniversalTensorSquare_degreeTree43_163All
import Theorems.hex_d6.hex_a6.Thm_OAI_UniversalTensorSquare_degreeTree43_164All
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_49.hex_50.Thm_OAI_UniversalTensorSquare_sg10376
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes63
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 63. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg25757 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,4,2,2,2,2,1] := by
  exact rowSquare_join (by decide) sg8415 sg10376

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 43. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree43_165All_oai : degreeTree43_165.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25757,degreeTree43_163All,degreeTree43_164All⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_165All_oai := @OAI.UniversalTensorSquare.degreeTree43_165All_oai
