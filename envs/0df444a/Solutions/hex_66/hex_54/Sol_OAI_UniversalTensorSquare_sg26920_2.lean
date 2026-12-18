-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26920
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:56.947805+00:00
-- url     : https://prove2.me/submissions/7edb824d-4730-40dd-a32f-8ece3e476795

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_b3.hex_0b.Thm_OAI_UniversalTensorSquare_sg10226

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,6,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10226

end UniversalTensorSquare
end
end OAI
