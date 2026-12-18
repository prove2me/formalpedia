-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26683
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:05.26666+00:00
-- url     : https://prove2.me/submissions/bdfd79ab-5491-40ce-a746-2ea192fd92d4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_dc.hex_67.Thm_OAI_UniversalTensorSquare_sg10218

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,5,4,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10218

end UniversalTensorSquare
end
end OAI
