-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30548
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:42.032858+00:00
-- url     : https://prove2.me/submissions/61d37a1b-83df-4fc1-9b8b-eb84f1026728

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_9f.hex_2c.Thm_OAI_UniversalTensorSquare_sg9802

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,5,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8660 _root_.OAI.UniversalTensorSquare.sg9802

end UniversalTensorSquare
end
end OAI
