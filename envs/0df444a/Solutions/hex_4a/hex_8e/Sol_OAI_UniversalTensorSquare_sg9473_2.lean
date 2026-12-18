-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9473
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:20.844265+00:00
-- url     : https://prove2.me/submissions/f7ee6dea-7d90-4eab-a2f2-ce0e8428d4d0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_bb.Thm_OAI_UniversalTensorSquare_sg1430
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [5,3,3,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1430 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
