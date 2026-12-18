-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30086
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:47.28287+00:00
-- url     : https://prove2.me/submissions/ff82f588-8d32-43c2-bb40-61b7bb963886

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_19.hex_d0.Thm_OAI_UniversalTensorSquare_sg10405

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,4,4,3,3,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10405

end UniversalTensorSquare
end
end OAI
