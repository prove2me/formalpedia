-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9240
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.711404+00:00
-- url     : https://prove2.me/submissions/0d340a48-4efd-4d4f-b1f7-1097eb2be8c6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_65.Thm_OAI_UniversalTensorSquare_sg1945
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,4,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1945 _root_.OAI.UniversalTensorSquare.sg838

end UniversalTensorSquare
end
end OAI
