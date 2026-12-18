-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11279
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:43.050945+00:00
-- url     : https://prove2.me/submissions/fe8b2540-40d1-40ee-8a2c-c91e95063664

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,2,1,1,1,1,1,1,1,1,1] [4,4,4,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1767 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
