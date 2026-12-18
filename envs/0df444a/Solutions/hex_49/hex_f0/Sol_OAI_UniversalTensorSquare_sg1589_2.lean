-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1589
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:12.100352+00:00
-- url     : https://prove2.me/submissions/e9175edd-e183-4179-867e-cb1b3aba9328

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,2,2,2,1] [3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [3,3] [2,2,2] 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg74

end UniversalTensorSquare
end
end OAI
