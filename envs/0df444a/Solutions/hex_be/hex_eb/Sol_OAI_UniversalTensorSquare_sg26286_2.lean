-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26286
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:43.367375+00:00
-- url     : https://prove2.me/submissions/7fdb5c5a-9e77-430c-85eb-4d1728e50b70

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_9f.hex_42.Thm_OAI_UniversalTensorSquare_sg10307

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,5,5,5,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10307

end UniversalTensorSquare
end
end OAI
