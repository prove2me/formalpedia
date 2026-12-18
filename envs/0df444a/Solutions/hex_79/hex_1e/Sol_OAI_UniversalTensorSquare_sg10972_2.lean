-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10972
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:00.407206+00:00
-- url     : https://prove2.me/submissions/582add28-453f-4d76-a9a4-32d3c9a5379b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_05.Thm_OAI_UniversalTensorSquare_sg1637
import Theorems.hex_c1.hex_65.Thm_OAI_UniversalTensorSquare_sg768

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [7,5,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1637 _root_.OAI.UniversalTensorSquare.sg768

end UniversalTensorSquare
end
end OAI
