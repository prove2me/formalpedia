-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7589
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:22.11414+00:00
-- url     : https://prove2.me/submissions/efc7d0bf-e211-45d0-b577-c3ec95041db9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892
import Theorems.hex_48.hex_0c.Thm_OAI_UniversalTensorSquare_sg1007

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,5,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg892 _root_.OAI.UniversalTensorSquare.sg1007

end UniversalTensorSquare
end
end OAI
