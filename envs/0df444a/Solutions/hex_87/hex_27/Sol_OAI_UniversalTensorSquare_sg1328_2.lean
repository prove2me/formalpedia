-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1328
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:48.693701+00:00
-- url     : https://prove2.me/submissions/a911664a-1878-4adb-9893-ab1cee4e344f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_78.Thm_OAI_UniversalTensorSquare_sg20
import Theorems.hex_15.hex_65.Thm_OAI_UniversalTensorSquare_sg112

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20 _root_.OAI.UniversalTensorSquare.sg112

end UniversalTensorSquare
end
end OAI
