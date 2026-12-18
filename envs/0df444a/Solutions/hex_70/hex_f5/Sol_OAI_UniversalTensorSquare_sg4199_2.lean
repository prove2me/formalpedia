-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4199
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:47.238305+00:00
-- url     : https://prove2.me/submissions/9bc332e3-d6af-4979-a70c-782ea3202079

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,1,1,1] [4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2,2] [2,2,2] 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
