-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9828
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:56.305131+00:00
-- url     : https://prove2.me/submissions/10698b1f-8d21-4e06-8b26-670c84c4f4e3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1377 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
