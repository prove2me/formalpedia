-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10369
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:48.530041+00:00
-- url     : https://prove2.me/submissions/5a3de212-2c8d-4dbd-8052-fa000aff1c83

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339
import Theorems.hex_f5.hex_df.Thm_OAI_UniversalTensorSquare_sg1342

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1339 _root_.OAI.UniversalTensorSquare.sg1342

end UniversalTensorSquare
end
end OAI
