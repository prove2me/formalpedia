-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42757
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:29.42966+00:00
-- url     : https://prove2.me/submissions/bdcbe2f3-779f-47ad-87b9-b4da4729631f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_cc.Thm_OAI_UniversalTensorSquare_sg20708
import Theorems.hex_f0.hex_5e.Thm_OAI_UniversalTensorSquare_sg16565

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,7,7,6,3,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20708 _root_.OAI.UniversalTensorSquare.sg16565

end UniversalTensorSquare
end
end OAI
