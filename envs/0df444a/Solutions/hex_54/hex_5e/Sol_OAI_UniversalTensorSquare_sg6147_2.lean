-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6147
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:41.554432+00:00
-- url     : https://prove2.me/submissions/a48c4cff-f84c-4b34-97fc-ac862650e9fc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e3.hex_c2.Thm_OAI_UniversalTensorSquare_sg1682
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1682 _root_.OAI.UniversalTensorSquare.sg178

end UniversalTensorSquare
end
end OAI
