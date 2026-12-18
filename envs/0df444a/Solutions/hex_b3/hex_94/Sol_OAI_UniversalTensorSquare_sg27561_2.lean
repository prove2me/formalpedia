-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27561
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:43.448502+00:00
-- url     : https://prove2.me/submissions/d15763e8-a779-4e81-91a8-3ce7bc8e55ed

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_96.hex_d6.Thm_OAI_UniversalTensorSquare_sg10220

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,8,5,5,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10220

end UniversalTensorSquare
end
end OAI
