-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38363
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:39.87948+00:00
-- url     : https://prove2.me/submissions/fed92029-f304-4397-a035-b8561e447586

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_52.hex_e5.Thm_OAI_UniversalTensorSquare_sg20860
import Theorems.hex_35.hex_ba.Thm_OAI_UniversalTensorSquare_sg15765

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,8,5,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20860 _root_.OAI.UniversalTensorSquare.sg15765

end UniversalTensorSquare
end
end OAI
