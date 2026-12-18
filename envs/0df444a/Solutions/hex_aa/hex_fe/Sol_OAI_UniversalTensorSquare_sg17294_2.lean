-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17294
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:34.231486+00:00
-- url     : https://prove2.me/submissions/21290c19-b141-4fb9-abba-8f4ab2dbb987

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_b0.Thm_OAI_UniversalTensorSquare_sg3556
import Theorems.hex_d1.hex_18.Thm_OAI_UniversalTensorSquare_sg4308

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,5,5,5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3556 _root_.OAI.UniversalTensorSquare.sg4308

end UniversalTensorSquare
end
end OAI
