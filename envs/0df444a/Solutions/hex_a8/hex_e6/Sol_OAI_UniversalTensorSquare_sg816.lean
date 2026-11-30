-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg816
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T22:11:35.209206+00:00
-- url     : https://prove2.me/submissions/fc3c3b15-8e32-4992-8d4b-7be6f48dae4e

import Mathlib
import Definitions.hex_3a.hex_91.Def_OAIQ259US002
import Definitions.hex_39.hex_f4.Def_OAIQ259US003
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_fc.hex_ad.Thm_OAI_UniversalTensorSquare_rowSquare_compact

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLeaves3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Leaves 3. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sgCert816 : solveCompact 10 (.full [4,4,2]) (.full [4,2,1,1,1,1]) (.full [4,2,1,1,1,1])
    (certificateEdges [4,2,1,1,1,1] [4,2,1,1,1,1] [4,4,2] (Equiv.refl (Fin 10)) sgB816 sgT816) sgFlag816 = 4 := by
  decide +kernel

lemma sg816_oai : RowSquare [4,2,1,1,1,1] [3,3,2,2] := by
  apply rowSquare_compact (n := 10) (cs := [4,2,1,1,1,1]) (ts := [4,4,2])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl sgB816 sgT816 sgFlag816
  change solveCompact 10 (.full [4,4,2]) (.full [4,2,1,1,1,1]) (.full [4,2,1,1,1,1])
    (certificateEdges [4,2,1,1,1,1] [4,2,1,1,1,1] [4,4,2] (Equiv.refl (Fin 10)) sgB816 sgT816) sgFlag816 ≠ 0
  rw [sgCert816]
  norm_num

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg816_oai := @OAI.UniversalTensorSquare.sg816_oai
