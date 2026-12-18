-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38760
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:49.615711+00:00
-- url     : https://prove2.me/submissions/0535ed8d-8479-400a-a1f4-ab6a95c18bd2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7b.hex_a0.Thm_OAI_UniversalTensorSquare_sg20423
import Theorems.hex_e8.hex_21.Thm_OAI_UniversalTensorSquare_sg18217

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,8,5,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20423 _root_.OAI.UniversalTensorSquare.sg18217

end UniversalTensorSquare
end
end OAI
