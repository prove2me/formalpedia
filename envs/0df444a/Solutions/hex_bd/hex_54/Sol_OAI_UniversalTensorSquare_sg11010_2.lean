-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:01.198897+00:00
-- url     : https://prove2.me/submissions/9b8b5289-0c41-4a31-925c-1d7dde70a021

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_05.Thm_OAI_UniversalTensorSquare_sg1637
import Theorems.hex_5c.hex_cc.Thm_OAI_UniversalTensorSquare_sg774

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [8,4,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1637 _root_.OAI.UniversalTensorSquare.sg774

end UniversalTensorSquare
end
end OAI
