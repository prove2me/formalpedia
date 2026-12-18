-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9937
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:39.002486+00:00
-- url     : https://prove2.me/submissions/a68d90f4-2d78-4cf3-8432-86b022d34730

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_24.hex_15.Thm_OAI_UniversalTensorSquare_sg1382
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,5,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1382 _root_.OAI.UniversalTensorSquare.sg1339

end UniversalTensorSquare
end
end OAI
