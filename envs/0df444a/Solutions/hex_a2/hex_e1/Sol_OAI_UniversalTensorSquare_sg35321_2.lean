-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35321
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:10.037803+00:00
-- url     : https://prove2.me/submissions/84c6eb8a-41d6-4e83-b092-85209620146a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_3a.hex_fe.Thm_OAI_UniversalTensorSquare_sg17343

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,10,5,5,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17343

end UniversalTensorSquare
end
end OAI
