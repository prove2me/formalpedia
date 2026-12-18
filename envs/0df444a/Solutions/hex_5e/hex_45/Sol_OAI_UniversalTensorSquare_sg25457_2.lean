-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25457
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:12.131469+00:00
-- url     : https://prove2.me/submissions/ec430396-4e4b-4077-aa5e-489ad96e0079

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_b5.Thm_OAI_UniversalTensorSquare_sg8423
import Theorems.hex_a8.hex_2c.Thm_OAI_UniversalTensorSquare_sg10250

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,4,4,4,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8423 _root_.OAI.UniversalTensorSquare.sg10250

end UniversalTensorSquare
end
end OAI
