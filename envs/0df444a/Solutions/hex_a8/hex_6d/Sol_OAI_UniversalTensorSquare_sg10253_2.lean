-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10253
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:42.466487+00:00
-- url     : https://prove2.me/submissions/29e48236-c55b-40fe-ae5f-fc1481a37663

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_2b.hex_02.Thm_OAI_UniversalTensorSquare_sg6907

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,3,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6907

end UniversalTensorSquare
end
end OAI
