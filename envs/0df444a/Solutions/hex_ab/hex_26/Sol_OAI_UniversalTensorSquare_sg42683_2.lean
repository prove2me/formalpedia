-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42683
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:20.915257+00:00
-- url     : https://prove2.me/submissions/e1aaf038-2b1c-4c1b-8be6-9b20fca62c7d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_df.hex_6b.Thm_OAI_UniversalTensorSquare_sg20504
import Theorems.hex_94.hex_87.Thm_OAI_UniversalTensorSquare_sg17844

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,6,6,6,5,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20504 _root_.OAI.UniversalTensorSquare.sg17844

end UniversalTensorSquare
end
end OAI
