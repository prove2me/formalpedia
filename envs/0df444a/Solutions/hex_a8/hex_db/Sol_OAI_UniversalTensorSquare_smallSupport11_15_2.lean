-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport11_15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:56.389653+00:00
-- url     : https://prove2.me/submissions/a1e9cd55-fbd8-4f57-b06e-e8f93c9c72d1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,3,1] [5,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2,2] [2,2,2] 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg23

end UniversalTensorSquare
end
end OAI
