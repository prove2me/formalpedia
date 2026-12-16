-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1332
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:49.255328+00:00
-- url     : https://prove2.me/submissions/4e071a42-93bf-4dbe-99a6-59f237685f1d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_13.hex_f1.Thm_OAI_UniversalTensorSquare_sg909

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg909

end UniversalTensorSquare
end
end OAI
