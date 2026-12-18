-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12233
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:17.500555+00:00
-- url     : https://prove2.me/submissions/dd0d2c7e-0e3f-4373-bd31-0ca1cda59ce3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_fc.hex_03.Thm_OAI_UniversalTensorSquare_sg5283

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,4,4,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [4,2] [4,1,1] 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg5283

end UniversalTensorSquare
end
end OAI
