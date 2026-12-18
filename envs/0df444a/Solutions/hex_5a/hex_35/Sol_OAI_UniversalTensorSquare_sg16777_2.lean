-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16777
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:33.434043+00:00
-- url     : https://prove2.me/submissions/0a878d57-2cd6-4ca1-84c7-7fc04a9d4c58

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_87.Thm_OAI_UniversalTensorSquare_sg3319
import Theorems.hex_ad.hex_79.Thm_OAI_UniversalTensorSquare_sg4488

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,7,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3319 _root_.OAI.UniversalTensorSquare.sg4488

end UniversalTensorSquare
end
end OAI
