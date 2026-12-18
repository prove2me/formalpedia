-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38195
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:09.185771+00:00
-- url     : https://prove2.me/submissions/6d077ab3-c835-46a7-9f9a-778ef3a7d135

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_f6.hex_6b.Thm_OAI_UniversalTensorSquare_sg17423

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,7,7,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20512 _root_.OAI.UniversalTensorSquare.sg17423

end UniversalTensorSquare
end
end OAI
