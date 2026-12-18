-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30193
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:48.007816+00:00
-- url     : https://prove2.me/submissions/00e9812b-e108-457f-b5cb-40cacab0adb7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_d9.hex_1e.Thm_OAI_UniversalTensorSquare_sg10501

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,4,3,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10501

end UniversalTensorSquare
end
end OAI
