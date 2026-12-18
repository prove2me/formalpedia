-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21920
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:23.465754+00:00
-- url     : https://prove2.me/submissions/8a338ae8-23b1-4610-af5a-12610f841c15

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_05.hex_06.Thm_OAI_UniversalTensorSquare_sg7360

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,5,5,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7360

end UniversalTensorSquare
end
end OAI
