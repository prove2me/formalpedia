-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41280
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:08.874427+00:00
-- url     : https://prove2.me/submissions/89aa339f-c3b5-4682-97b3-4c6cc5aa3927

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510
import Theorems.hex_17.hex_cc.Thm_OAI_UniversalTensorSquare_sg17693

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,9,7,6,5,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20510 _root_.OAI.UniversalTensorSquare.sg17693

end UniversalTensorSquare
end
end OAI
