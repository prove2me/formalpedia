-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32906
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:48.55057+00:00
-- url     : https://prove2.me/submissions/0627b512-5070-4268-b6ee-60252dcde603

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_0e.hex_b8.Thm_OAI_UniversalTensorSquare_sg14557
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,4,3,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,5,5,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg14557
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20710

end UniversalTensorSquare
end
end OAI
