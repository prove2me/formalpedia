-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30567
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:09.233766+00:00
-- url     : https://prove2.me/submissions/50f46e51-b383-4011-856d-7e151e241d94

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_21.hex_90.Thm_OAI_UniversalTensorSquare_sg10305

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,6,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10305

end UniversalTensorSquare
end
end OAI
