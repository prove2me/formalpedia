-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10222
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:58.291311+00:00
-- url     : https://prove2.me/submissions/7aab232e-74c6-4fdc-9368-85bc895c8d92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,4,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1330 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
