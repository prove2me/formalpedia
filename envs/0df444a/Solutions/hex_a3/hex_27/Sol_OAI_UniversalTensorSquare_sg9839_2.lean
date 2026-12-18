-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9839
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:27.750469+00:00
-- url     : https://prove2.me/submissions/68c64130-f179-4d82-9e4a-225ae1d3325c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e4.hex_83.Thm_OAI_UniversalTensorSquare_sg1379
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,5,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1379 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
