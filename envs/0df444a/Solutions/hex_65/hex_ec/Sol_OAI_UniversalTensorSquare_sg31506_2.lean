-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31506
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:27.027255+00:00
-- url     : https://prove2.me/submissions/0630e7fd-23f5-4c11-a063-9ad9ec9ce8a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_4e.Thm_OAI_UniversalTensorSquare_sg8494
import Theorems.hex_8c.hex_84.Thm_OAI_UniversalTensorSquare_sg10240

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,7,6,5,4,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8494 _root_.OAI.UniversalTensorSquare.sg10240

end UniversalTensorSquare
end
end OAI
