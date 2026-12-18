-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10272
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:43.078064+00:00
-- url     : https://prove2.me/submissions/59f33adf-f0b7-42e2-b4be-09dd882f56c3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331
import Theorems.hex_f5.hex_df.Thm_OAI_UniversalTensorSquare_sg1342

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1331 _root_.OAI.UniversalTensorSquare.sg1342

end UniversalTensorSquare
end
end OAI
