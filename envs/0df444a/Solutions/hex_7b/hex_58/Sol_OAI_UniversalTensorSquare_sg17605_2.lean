-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17605
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:37.802108+00:00
-- url     : https://prove2.me/submissions/256daa0d-2501-4c30-a11e-1d089f5c7f42

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_fa.hex_f4.Thm_OAI_UniversalTensorSquare_sg13735

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,8,5,5,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2] [2,2] 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg13735

end UniversalTensorSquare
end
end OAI
