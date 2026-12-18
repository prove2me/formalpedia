-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10395
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:34.887657+00:00
-- url     : https://prove2.me/submissions/b245931f-f34d-4b46-b1bf-4b06b5965fae

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336
import Theorems.hex_50.hex_3b.Thm_OAI_UniversalTensorSquare_sg1348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,6,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1336 _root_.OAI.UniversalTensorSquare.sg1348

end UniversalTensorSquare
end
end OAI
