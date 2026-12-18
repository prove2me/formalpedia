-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12145
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:03.935976+00:00
-- url     : https://prove2.me/submissions/26eb84da-be39-4937-96b8-e4eea487727b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_74.hex_a0.Thm_OAI_UniversalTensorSquare_sg2051

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1202 _root_.OAI.UniversalTensorSquare.sg2051

end UniversalTensorSquare
end
end OAI
