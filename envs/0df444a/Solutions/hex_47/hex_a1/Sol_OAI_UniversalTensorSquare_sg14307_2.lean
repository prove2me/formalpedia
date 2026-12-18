-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14307
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:18.058013+00:00
-- url     : https://prove2.me/submissions/6598c67f-44a1-415d-a04a-987ef9ed141b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_f3.hex_d1.Thm_OAI_UniversalTensorSquare_sg4832

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,3,2,2,2,2,2,2,1,1] [7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [6,4] [6,2,2] 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg4832

end UniversalTensorSquare
end
end OAI
