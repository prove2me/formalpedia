-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21700
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:48.88878+00:00
-- url     : https://prove2.me/submissions/ad71f7f4-8c05-4088-b1bd-faff8fbd5137

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151
import Theorems.hex_e2.hex_4a.Thm_OAI_UniversalTensorSquare_sg7558

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,5,4,4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6151 _root_.OAI.UniversalTensorSquare.sg7558

end UniversalTensorSquare
end
end OAI
