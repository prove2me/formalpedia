-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31752
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:07.715727+00:00
-- url     : https://prove2.me/submissions/8fa0fdc6-0666-4d9f-8526-6f689cffc2f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b9.hex_18.Thm_OAI_UniversalTensorSquare_sg8476
import Theorems.hex_49.hex_50.Thm_OAI_UniversalTensorSquare_sg10376

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,8,6,4,3,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8476 _root_.OAI.UniversalTensorSquare.sg10376

end UniversalTensorSquare
end
end OAI
