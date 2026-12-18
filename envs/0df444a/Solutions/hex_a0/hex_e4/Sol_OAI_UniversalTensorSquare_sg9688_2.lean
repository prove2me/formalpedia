-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9688
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:55.026319+00:00
-- url     : https://prove2.me/submissions/3bda57a5-f525-4453-8589-d6a1c9aba843

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_24.hex_15.Thm_OAI_UniversalTensorSquare_sg1382
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,3,3,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1382 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
