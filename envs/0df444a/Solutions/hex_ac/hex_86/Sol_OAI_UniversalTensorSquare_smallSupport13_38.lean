-- Prove2me | solution 1 for OAI.UniversalTensorSquare.smallSupport13_38
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T00:25:21.060486+00:00
-- url     : https://prove2.me/submissions/92492725-184c-4b0b-9ae3-569173813bfb

import Mathlib
import Definitions.hex_7d.hex_31.Def_OAIQ259US004
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_fc.hex_ad.Thm_OAI_UniversalTensorSquare_rowSquare_compact
import Theorems.hex_99.hex_62.Thm_OAI_UniversalTensorSquare_smallCert13_38

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_SmallContracts13_9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small Contracts 13 9. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma smallSupport13_38_oai : RowSquare [4,4,3,2] [10,2,1] := by
  apply rowSquare_compact (n := 13) (cs := [4,4,3,2]) (ts := [3,2,1,1,1,1,1,1,1,1])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl smallB13_38 smallT13_38 smallFlag13_38
  change solveCompact 13 (.full [3,2,1,1,1,1,1,1,1,1]) (.full [4,4,3,2]) (.full [4,4,3,2])
    (certificateEdges [4,4,3,2] [4,4,3,2] [3,2,1,1,1,1,1,1,1,1] (Equiv.refl (Fin 13)) smallB13_38 smallT13_38) smallFlag13_38 ≠ 0
  rw [smallCert13_38]
  norm_num

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.smallSupport13_38_oai := @OAI.UniversalTensorSquare.smallSupport13_38_oai
