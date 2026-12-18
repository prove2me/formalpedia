-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10274
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:43.184489+00:00
-- url     : https://prove2.me/submissions/c11cb95e-d8d1-45e4-8c09-5bdaf0b0d807

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332
import Theorems.hex_f5.hex_df.Thm_OAI_UniversalTensorSquare_sg1342

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1332 _root_.OAI.UniversalTensorSquare.sg1342

end UniversalTensorSquare
end
end OAI
