-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42967
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:20.907639+00:00
-- url     : https://prove2.me/submissions/c8e50875-faa6-4018-af6c-f5bda9bb0b88

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_dd.hex_9a.Thm_OAI_UniversalTensorSquare_sg13710

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,8,7,6,6,3,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [8,4,4,3,3,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg20512
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13710

end UniversalTensorSquare
end
end OAI
