-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25187
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:37.846495+00:00
-- url     : https://prove2.me/submissions/a0ecbf5a-34db-4cec-a49c-3ad4598aed01

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_c4.hex_b1.Thm_OAI_UniversalTensorSquare_sg5276
import Theorems.hex_d0.hex_d9.Thm_OAI_UniversalTensorSquare_sg10601

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,5,3,3,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,5,3,2,1,1,1,1,1,1] [9,4,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5276
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10601

end UniversalTensorSquare
end
end OAI
