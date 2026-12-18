-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7583
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:21.392483+00:00
-- url     : https://prove2.me/submissions/276b8882-2479-4044-af21-144b5a6e8b35

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,5,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg595 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
