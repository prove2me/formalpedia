-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10300
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:45.984883+00:00
-- url     : https://prove2.me/submissions/76eb247c-3812-4896-b845-995fb0e82f92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,5,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1335 _root_.OAI.UniversalTensorSquare.sg1339

end UniversalTensorSquare
end
end OAI
