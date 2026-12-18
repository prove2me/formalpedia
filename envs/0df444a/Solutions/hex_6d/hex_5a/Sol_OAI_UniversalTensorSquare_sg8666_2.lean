-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8666
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:39.1283+00:00
-- url     : https://prove2.me/submissions/76673381-61f9-4050-9cc7-f3dd69033bc0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bd.hex_2b.Thm_OAI_UniversalTensorSquare_sg543
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,1,1,1,1,1,1] [4,4,4,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg543 _root_.OAI.UniversalTensorSquare.sg1754

end UniversalTensorSquare
end
end OAI
