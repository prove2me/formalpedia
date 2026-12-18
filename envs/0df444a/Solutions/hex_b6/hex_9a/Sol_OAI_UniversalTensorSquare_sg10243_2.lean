-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10243
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:41.776147+00:00
-- url     : https://prove2.me/submissions/8eaa277d-e44b-4a53-b052-bc95b69b3a9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,5,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1331 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
