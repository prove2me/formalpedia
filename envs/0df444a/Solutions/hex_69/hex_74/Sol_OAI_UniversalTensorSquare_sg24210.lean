-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg24210
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T05:22:59.737195+00:00
-- url     : https://prove2.me/submissions/fe1d5b2d-a33f-4e2f-8e3d-ea65fd8ad792

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_fa.Thm_OAI_UniversalTensorSquare_sg10625
import Theorems.hex_e2.hex_33.Thm_OAI_UniversalTensorSquare_sg1687
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 19. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8351 : RowSquare [5,5,3,2,1,1,1,1,1,1] [3,3,3,3,3,2,2,1,1] := by
  exact rowSquare_join (by decide) sg586 sg1687

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes59
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 59. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg24210_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,6,4,4,1,1] := by
  exact rowSquare_join (by decide) sg8351 sg10625

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg24210_oai := @OAI.UniversalTensorSquare.sg24210_oai
