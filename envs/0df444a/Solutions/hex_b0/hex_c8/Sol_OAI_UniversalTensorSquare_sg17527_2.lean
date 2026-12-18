-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17527
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:37.842522+00:00
-- url     : https://prove2.me/submissions/9147ab4b-f6f2-4911-9141-ae9a2f4ef511

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_0e.hex_f2.Thm_OAI_UniversalTensorSquare_sg13708

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,5,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2] [2,2] 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg13708

end UniversalTensorSquare
end
end OAI
