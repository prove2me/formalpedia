-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9562
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:53.708262+00:00
-- url     : https://prove2.me/submissions/56c840a1-9b0f-4edb-8dcb-114f02ee537d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg1038

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,5,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1762 _root_.OAI.UniversalTensorSquare.sg1038

end UniversalTensorSquare
end
end OAI
