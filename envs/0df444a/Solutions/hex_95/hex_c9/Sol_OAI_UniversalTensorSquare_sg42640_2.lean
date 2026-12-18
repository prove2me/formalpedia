-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42640
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:20.502481+00:00
-- url     : https://prove2.me/submissions/922bab92-a52a-4501-b6ab-4ec67cceba59

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_20.hex_8e.Thm_OAI_UniversalTensorSquare_sg20728
import Theorems.hex_ed.hex_70.Thm_OAI_UniversalTensorSquare_sg16440

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,12,7,7,7,5,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20728 _root_.OAI.UniversalTensorSquare.sg16440

end UniversalTensorSquare
end
end OAI
