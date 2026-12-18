-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18924
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:45.193654+00:00
-- url     : https://prove2.me/submissions/9ce74268-3140-48f5-917f-ce400a2da85d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_9e.hex_64.Thm_OAI_UniversalTensorSquare_sg14132

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,7,2,2,2,2,1,1,1,1,1,1,1,1,1] [7,7,6,6,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14132

end UniversalTensorSquare
end
end OAI
