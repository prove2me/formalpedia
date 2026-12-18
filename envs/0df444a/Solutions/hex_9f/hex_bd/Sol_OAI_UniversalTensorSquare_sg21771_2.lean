-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21771
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:07.686157+00:00
-- url     : https://prove2.me/submissions/7526d262-0e76-425f-9829-f5b62415fba2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_7e.hex_81.Thm_OAI_UniversalTensorSquare_sg7658

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,4,4,4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6154 _root_.OAI.UniversalTensorSquare.sg7658

end UniversalTensorSquare
end
end OAI
