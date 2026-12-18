-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42298
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:35.957482+00:00
-- url     : https://prove2.me/submissions/79e319b6-ec4e-466b-8c44-f8ec0120671a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710
import Theorems.hex_c0.hex_0c.Thm_OAI_UniversalTensorSquare_sg16445

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,8,7,7,5,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20710 _root_.OAI.UniversalTensorSquare.sg16445

end UniversalTensorSquare
end
end OAI
