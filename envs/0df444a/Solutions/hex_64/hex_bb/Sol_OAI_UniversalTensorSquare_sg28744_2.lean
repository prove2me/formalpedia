-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28744
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:35.751068+00:00
-- url     : https://prove2.me/submissions/7986f84a-c919-4573-9e3c-7bdb4296aedf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_8f.hex_6d.Thm_OAI_UniversalTensorSquare_sg10395

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,4,4,4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10395

end UniversalTensorSquare
end
end OAI
