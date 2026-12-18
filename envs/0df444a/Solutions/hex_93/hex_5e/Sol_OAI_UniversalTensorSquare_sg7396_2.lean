-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7396
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:37.619513+00:00
-- url     : https://prove2.me/submissions/e216524f-5b2d-4360-9253-1b6233b2174e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b7.hex_c3.Thm_OAI_UniversalTensorSquare_sg621
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [6,5,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg621 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
