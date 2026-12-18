-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:21.029505+00:00
-- url     : https://prove2.me/submissions/3ea41f8c-5a75-4f76-ba62-24b3b6ee199f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_54.Thm_OAI_UniversalTensorSquare_sg8434
import Theorems.hex_a8.hex_2c.Thm_OAI_UniversalTensorSquare_sg10250

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,4,4,4,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8434 _root_.OAI.UniversalTensorSquare.sg10250

end UniversalTensorSquare
end
end OAI
