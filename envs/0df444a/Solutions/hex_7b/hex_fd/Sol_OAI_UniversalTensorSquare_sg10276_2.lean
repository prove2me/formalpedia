-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10276
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:43.211815+00:00
-- url     : https://prove2.me/submissions/a9116453-5a95-40ba-ac52-381d7fac30df

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,4,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1335 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
