-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23612
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:00.440125+00:00
-- url     : https://prove2.me/submissions/9197ec68-cb22-42a1-b866-d38d4c07d8fa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_48.hex_b4.Thm_OAI_UniversalTensorSquare_sg8282
import Theorems.hex_fd.hex_90.Thm_OAI_UniversalTensorSquare_sg7780

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,3,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8282 _root_.OAI.UniversalTensorSquare.sg7780

end UniversalTensorSquare
end
end OAI
