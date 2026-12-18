-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32657
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:37.614859+00:00
-- url     : https://prove2.me/submissions/a4641d5e-a271-451b-a61e-d0f9f198a0b6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_fe.hex_cc.Thm_OAI_UniversalTensorSquare_sg17208

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,10,8,4,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17208

end UniversalTensorSquare
end
end OAI
