-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15672
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.022058+00:00
-- url     : https://prove2.me/submissions/f3491e02-004e-4b71-9907-4f599377776b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_35.hex_48.Thm_OAI_UniversalTensorSquare_sg2251
import Theorems.hex_c0.hex_1f.Thm_OAI_UniversalTensorSquare_sg4842

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,3,2,1,1,1,1,1,1,1,1,1] [4,4,4,4,4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2251 _root_.OAI.UniversalTensorSquare.sg4842

end UniversalTensorSquare
end
end OAI
