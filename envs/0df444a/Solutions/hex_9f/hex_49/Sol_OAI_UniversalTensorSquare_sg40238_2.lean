-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40238
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:18.653541+00:00
-- url     : https://prove2.me/submissions/d75b0df6-4a5d-4bc8-81f4-ca4f995d8ecd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c1.hex_4c.Thm_OAI_UniversalTensorSquare_sg792
import Theorems.hex_db.hex_9c.Thm_OAI_UniversalTensorSquare_sg23673
import Theorems.hex_0e.hex_00.Thm_OAI_UniversalTensorSquare_sg460

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,6,6,6,6,6,5,5,5,1,1,1,1] := by
  have h12 : RowSquare [12,11,5,4,3,2,2,2,2,2,2,2,2,1,1] [9,8,8,8,8,5,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg792 _root_.OAI.UniversalTensorSquare.sg23673
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg460

end UniversalTensorSquare
end
end OAI
