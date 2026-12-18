-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42158
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:43.971624+00:00
-- url     : https://prove2.me/submissions/821b9832-de93-42ef-bbe7-73fc5490f969

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_58.Thm_OAI_UniversalTensorSquare_sg841
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_d6.hex_bd.Thm_OAI_UniversalTensorSquare_sg8073

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,7,7,5,5,3,2,2,2,2,2,1] := by
  have h12 : RowSquare [12,10,4,3,2,1,1,1,1,1,1,1,1,1,1] [5,5,5,5,5,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg841 _root_.OAI.UniversalTensorSquare.sg20316
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8073

end UniversalTensorSquare
end
end OAI
