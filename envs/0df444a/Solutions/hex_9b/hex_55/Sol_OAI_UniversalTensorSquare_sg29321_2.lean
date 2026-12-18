-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29321
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:24.950005+00:00
-- url     : https://prove2.me/submissions/a7ac604f-fe0a-4a5d-a8cf-858502c1cd08

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_cb.hex_18.Thm_OAI_UniversalTensorSquare_sg10394

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,4,4,4,4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10394

end UniversalTensorSquare
end
end OAI
