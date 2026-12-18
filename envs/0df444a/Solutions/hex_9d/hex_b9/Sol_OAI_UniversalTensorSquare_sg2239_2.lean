-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2239
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.077955+00:00
-- url     : https://prove2.me/submissions/8504febf-1ddf-4363-a433-81fa9fa86ded

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_21.hex_91.Thm_OAI_UniversalTensorSquare_sg564

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1] [4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2] [2,2] 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg564

end UniversalTensorSquare
end
end OAI
