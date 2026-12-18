-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26946
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:17.289096+00:00
-- url     : https://prove2.me/submissions/f663c09a-37d5-4e5f-9c3c-9d08d19f2f20

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_68.hex_1a.Thm_OAI_UniversalTensorSquare_sg10230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,7,5,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10230

end UniversalTensorSquare
end
end OAI
