-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7875
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:38.317528+00:00
-- url     : https://prove2.me/submissions/4edcf504-2f5c-4aa9-a022-704dea01d7b1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4a.hex_18.Thm_OAI_UniversalTensorSquare_sg536
import Theorems.hex_05.hex_db.Thm_OAI_UniversalTensorSquare_sg1175

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [6,3,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg536 _root_.OAI.UniversalTensorSquare.sg1175

end UniversalTensorSquare
end
end OAI
