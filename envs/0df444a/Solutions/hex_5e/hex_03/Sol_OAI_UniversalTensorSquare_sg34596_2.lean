-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34596
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:18.359008+00:00
-- url     : https://prove2.me/submissions/6eca1a55-e6b5-4c8d-8d34-ee96a65f5894

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_f0.Thm_OAI_UniversalTensorSquare_sg20758
import Theorems.hex_ea.hex_a9.Thm_OAI_UniversalTensorSquare_sg16237

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,10,8,6,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20758 _root_.OAI.UniversalTensorSquare.sg16237

end UniversalTensorSquare
end
end OAI
