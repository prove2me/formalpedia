-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34443
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:15.280033+00:00
-- url     : https://prove2.me/submissions/3a52dd8a-0536-4ab3-bc2d-fc953587df29

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2d.hex_c6.Thm_OAI_UniversalTensorSquare_sg20753
import Theorems.hex_ea.hex_a9.Thm_OAI_UniversalTensorSquare_sg16237

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,8,7,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20753 _root_.OAI.UniversalTensorSquare.sg16237

end UniversalTensorSquare
end
end OAI
