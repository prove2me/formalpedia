-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31754
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:07.766917+00:00
-- url     : https://prove2.me/submissions/cb7e9cfb-efb9-42a4-994a-81f21a9e1c05

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_36.hex_f3.Thm_OAI_UniversalTensorSquare_sg8480
import Theorems.hex_35.hex_1c.Thm_OAI_UniversalTensorSquare_sg10373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,8,6,4,4,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8480 _root_.OAI.UniversalTensorSquare.sg10373

end UniversalTensorSquare
end
end OAI
