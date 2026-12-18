-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35510
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:23.206517+00:00
-- url     : https://prove2.me/submissions/71f55e7a-f6a6-4314-87ed-6b4ee2421119

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_8b.hex_5f.Thm_OAI_UniversalTensorSquare_sg21272
import Theorems.hex_3b.hex_fe.Thm_OAI_UniversalTensorSquare_sg14312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,6,6,6,6,6,6,3,2,1,1] := by
  have h12 : RowSquare [10,8,3,2,2,1,1,1,1,1,1,1,1,1,1] [7,5,5,4,4,4,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg21272
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14312

end UniversalTensorSquare
end
end OAI
