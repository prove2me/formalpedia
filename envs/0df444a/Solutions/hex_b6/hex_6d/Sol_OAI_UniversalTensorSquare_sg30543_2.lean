-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30543
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:41.664344+00:00
-- url     : https://prove2.me/submissions/5912faff-5659-4412-b52d-15bf00a85c50

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_14.hex_26.Thm_OAI_UniversalTensorSquare_sg10302

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,5,3,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10302

end UniversalTensorSquare
end
end OAI
