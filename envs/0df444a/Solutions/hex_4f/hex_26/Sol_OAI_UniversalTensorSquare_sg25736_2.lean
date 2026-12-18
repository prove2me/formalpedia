-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25736
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:38.406296+00:00
-- url     : https://prove2.me/submissions/5c2564d9-0a5d-43ff-8e55-106b9110c702

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_2c.Thm_OAI_UniversalTensorSquare_sg8525
import Theorems.hex_19.hex_07.Thm_OAI_UniversalTensorSquare_sg10130

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,5,5,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8525 _root_.OAI.UniversalTensorSquare.sg10130

end UniversalTensorSquare
end
end OAI
