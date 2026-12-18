-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26724
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:17.432546+00:00
-- url     : https://prove2.me/submissions/4c1ce66e-03d8-4a23-8c12-b97154f85d4a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_df.hex_3e.Thm_OAI_UniversalTensorSquare_sg10296

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,6,4,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10296

end UniversalTensorSquare
end
end OAI
