-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10229
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:41.670315+00:00
-- url     : https://prove2.me/submissions/042335b2-02f4-4899-9d5a-94ca5aff417b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,4,4,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1332 _root_.OAI.UniversalTensorSquare.sg1336

end UniversalTensorSquare
end
end OAI
