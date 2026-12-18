-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34028
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:24.787928+00:00
-- url     : https://prove2.me/submissions/cef03f88-d8da-441c-9885-14dfbd54c17b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510
import Theorems.hex_43.hex_b1.Thm_OAI_UniversalTensorSquare_sg17299

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,7,7,3,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20510 _root_.OAI.UniversalTensorSquare.sg17299

end UniversalTensorSquare
end
end OAI
