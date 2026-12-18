-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32923
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:10.168962+00:00
-- url     : https://prove2.me/submissions/5c353416-1816-4da7-9c7e-907cff85a82d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_94.Thm_OAI_UniversalTensorSquare_sg20342
import Theorems.hex_09.hex_75.Thm_OAI_UniversalTensorSquare_sg18286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,5,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20342 _root_.OAI.UniversalTensorSquare.sg18286

end UniversalTensorSquare
end
end OAI
