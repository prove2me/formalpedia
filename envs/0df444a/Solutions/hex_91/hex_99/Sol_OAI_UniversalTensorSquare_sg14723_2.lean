-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14723
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:37.843456+00:00
-- url     : https://prove2.me/submissions/aa084dc0-86f1-4bc7-b527-f57d9c6d5df0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_68.hex_ca.Thm_OAI_UniversalTensorSquare_sg6457

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,2,2,2,2,2,1,1] [7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [5,4] [6,3] 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg6457

end UniversalTensorSquare
end
end OAI
