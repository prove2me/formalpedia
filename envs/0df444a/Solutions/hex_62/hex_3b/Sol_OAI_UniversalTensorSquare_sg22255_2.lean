-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22255
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:52.341214+00:00
-- url     : https://prove2.me/submissions/8c51dd9b-e06a-40d6-8a7f-430260c37da0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_8a.hex_8d.Thm_OAI_UniversalTensorSquare_sg7344

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,8,5,5,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7344

end UniversalTensorSquare
end
end OAI
