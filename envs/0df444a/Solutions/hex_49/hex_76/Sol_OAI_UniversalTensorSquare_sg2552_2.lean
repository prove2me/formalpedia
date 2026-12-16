-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2552
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:19:49.585795+00:00
-- url     : https://prove2.me/submissions/b50ddf06-ba9a-43da-92b6-358d538b0a86

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179
import Theorems.hex_bf.hex_1c.Thm_OAI_UniversalTensorSquare_sg181

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1,1] [4,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg179 _root_.OAI.UniversalTensorSquare.sg181

end UniversalTensorSquare
end
end OAI
