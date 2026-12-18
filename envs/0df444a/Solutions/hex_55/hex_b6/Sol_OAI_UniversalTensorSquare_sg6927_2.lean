-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6927
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:35.347778+00:00
-- url     : https://prove2.me/submissions/ff47e447-1427-46ce-9575-57b33dd79185

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,3,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1001 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
