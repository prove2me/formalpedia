-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport13_28
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:21.381319+00:00
-- url     : https://prove2.me/submissions/473d984f-30d8-4779-baea-31ae4a53683b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_33.hex_03.Thm_OAI_UniversalTensorSquare_sg61

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2] [10,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,2,1] [4,1,1,1] 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg61

end UniversalTensorSquare
end
end OAI
