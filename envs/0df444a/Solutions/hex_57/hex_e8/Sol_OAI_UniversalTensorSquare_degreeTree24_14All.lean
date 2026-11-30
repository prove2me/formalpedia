-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree24_14All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T20:54:55.620204+00:00
-- url     : https://prove2.me/submissions/5cb2127a-75c2-41a2-b354-dc0dad78bbf1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_0b.hex_7c.Def_OAIQ259US008
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_fe.hex_7b.Thm_OAI_UniversalTensorSquare_degreeTree24_13All
import Theorems.hex_47.hex_fd.Thm_OAI_UniversalTensorSquare_degreeTree24_2All
import Theorems.hex_0a.hex_f4.Thm_OAI_UniversalTensorSquare_degreeTree24_5All
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_3a.hex_12.Thm_OAI_UniversalTensorSquare_sg10900
import Theorems.hex_35.hex_0e.Thm_OAI_UniversalTensorSquare_sg11963

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes27
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 27. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg11520 : RowSquare [7,6,2,2,2,2,1,1] [5,3,3,3,3,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg0 sg10900

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 28. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg11902 : RowSquare [8,6,2,2,2,2,1,1] [6,3,3,3,3,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg0 sg11520

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof24
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 24. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree24_6All : degreeTree24_6.All (RowSquare [8,6,2,2,2,2,1,1]) := by
  exact ⟨sg11902,degreeTree24_2All,degreeTree24_5All⟩

lemma degreeTree24_14All_oai : degreeTree24_14.All (RowSquare [8,6,2,2,2,2,1,1]) := by
  exact ⟨sg11963,degreeTree24_6All,degreeTree24_13All⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree24_14All_oai := @OAI.UniversalTensorSquare.degreeTree24_14All_oai
