-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9548
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:22.800258+00:00
-- url     : https://prove2.me/submissions/49461fc2-c4ab-4b85-92eb-933aeae0a103

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_31.Thm_OAI_UniversalTensorSquare_sg1419
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,4,4,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1419 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
