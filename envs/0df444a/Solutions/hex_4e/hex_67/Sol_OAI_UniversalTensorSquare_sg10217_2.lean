-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10217
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.717409+00:00
-- url     : https://prove2.me/submissions/55e59fb9-5d8f-458a-9cc6-e092bac5b238

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_87.hex_27.Thm_OAI_UniversalTensorSquare_sg1328
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1328 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
