-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30594
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:09.857516+00:00
-- url     : https://prove2.me/submissions/ce77ea65-b995-4848-aae7-3b0f5e1b48f0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_23.Thm_OAI_UniversalTensorSquare_sg8753
import Theorems.hex_be.hex_12.Thm_OAI_UniversalTensorSquare_sg9529

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,7,3,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8753 _root_.OAI.UniversalTensorSquare.sg9529

end UniversalTensorSquare
end
end OAI
