-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31339
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:52.365789+00:00
-- url     : https://prove2.me/submissions/3a4905b4-3973-4670-a29a-1c86c4c6d0d6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_b6.hex_c8.Thm_OAI_UniversalTensorSquare_sg10027

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,5,5,5,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg10027

end UniversalTensorSquare
end
end OAI
