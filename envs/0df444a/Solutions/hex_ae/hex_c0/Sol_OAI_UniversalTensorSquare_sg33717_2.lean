-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33717
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:21.910953+00:00
-- url     : https://prove2.me/submissions/d05a502e-dbf7-422e-bae9-d4eda9d2b82b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_75.hex_2d.Thm_OAI_UniversalTensorSquare_sg17197

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,8,7,4,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17197

end UniversalTensorSquare
end
end OAI
