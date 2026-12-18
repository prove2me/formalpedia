-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35081
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:06.011484+00:00
-- url     : https://prove2.me/submissions/3d81fb9c-a741-46b8-b2a1-697ec8fa6757

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_85.hex_70.Thm_OAI_UniversalTensorSquare_sg17331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,8,7,5,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17331

end UniversalTensorSquare
end
end OAI
