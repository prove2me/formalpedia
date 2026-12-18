-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26033
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:52.224183+00:00
-- url     : https://prove2.me/submissions/e87f33d1-3eeb-4c72-ae24-f8b2add33582

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_3d.hex_1b.Thm_OAI_UniversalTensorSquare_sg10224

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,5,3,3,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10224

end UniversalTensorSquare
end
end OAI
