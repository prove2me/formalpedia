-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39519
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:16.486293+00:00
-- url     : https://prove2.me/submissions/813d7a1e-a12c-436f-9b2a-00e58a1ff744

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710
import Theorems.hex_47.hex_4b.Thm_OAI_UniversalTensorSquare_sg16333

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,8,4,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20710 _root_.OAI.UniversalTensorSquare.sg16333

end UniversalTensorSquare
end
end OAI
