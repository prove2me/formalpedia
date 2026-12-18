-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40501
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:53.559228+00:00
-- url     : https://prove2.me/submissions/7cc96337-fa1f-4f2e-973a-61d88a7f18c6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_f7.hex_b8.Thm_OAI_UniversalTensorSquare_sg17375

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,7,7,7,6,5,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17375

end UniversalTensorSquare
end
end OAI
