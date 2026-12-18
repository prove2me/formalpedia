-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22407
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:54.186151+00:00
-- url     : https://prove2.me/submissions/59fad3f9-3ec1-4cbc-8d88-f336f0f35465

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151
import Theorems.hex_34.hex_b9.Thm_OAI_UniversalTensorSquare_sg7679

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,9,8,5,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6151 _root_.OAI.UniversalTensorSquare.sg7679

end UniversalTensorSquare
end
end OAI
