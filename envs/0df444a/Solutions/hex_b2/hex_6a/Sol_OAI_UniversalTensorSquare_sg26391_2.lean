-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26391
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:08.498167+00:00
-- url     : https://prove2.me/submissions/e0dd5298-6ffe-4caf-be2d-5ee01470f477

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg8867
import Theorems.hex_bd.hex_68.Thm_OAI_UniversalTensorSquare_sg9069

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,4,4,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8867 _root_.OAI.UniversalTensorSquare.sg9069

end UniversalTensorSquare
end
end OAI
