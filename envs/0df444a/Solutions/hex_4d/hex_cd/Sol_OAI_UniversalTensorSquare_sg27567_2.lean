-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27567
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:43.914826+00:00
-- url     : https://prove2.me/submissions/21fd53c3-d980-4908-9f02-fd5295bfd5b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_39.hex_27.Thm_OAI_UniversalTensorSquare_sg10242

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,8,6,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10242

end UniversalTensorSquare
end
end OAI
