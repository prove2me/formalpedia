-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42747
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:29.470693+00:00
-- url     : https://prove2.me/submissions/278d1720-c9d3-4758-b913-078ccc7ca650

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_cc.Thm_OAI_UniversalTensorSquare_sg20708
import Theorems.hex_72.hex_cb.Thm_OAI_UniversalTensorSquare_sg16547

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,7,7,5,4,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20708 _root_.OAI.UniversalTensorSquare.sg16547

end UniversalTensorSquare
end
end OAI
