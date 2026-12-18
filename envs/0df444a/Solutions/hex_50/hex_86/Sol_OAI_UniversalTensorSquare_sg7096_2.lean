-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7096
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:12.719607+00:00
-- url     : https://prove2.me/submissions/082d545e-c812-4037-b031-ee7d5bc13488

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_b3.Thm_OAI_UniversalTensorSquare_sg1378
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [5,5,5,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1378 _root_.OAI.UniversalTensorSquare.sg589

end UniversalTensorSquare
end
end OAI
