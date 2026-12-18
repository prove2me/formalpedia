-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25560
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:33.608512+00:00
-- url     : https://prove2.me/submissions/9c4d981a-cfd7-41b0-85b1-94a565d1a269

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_a8.hex_6d.Thm_OAI_UniversalTensorSquare_sg10253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,4,4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10253

end UniversalTensorSquare
end
end OAI
