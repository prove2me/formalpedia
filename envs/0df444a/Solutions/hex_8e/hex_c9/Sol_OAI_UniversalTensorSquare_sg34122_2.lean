-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34122
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:39.377544+00:00
-- url     : https://prove2.me/submissions/f083db78-25fd-4f07-b827-5553c4ff50a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_d8.Thm_OAI_UniversalTensorSquare_sg19623
import Theorems.hex_34.hex_67.Thm_OAI_UniversalTensorSquare_sg18928

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,5,4,4,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19623 _root_.OAI.UniversalTensorSquare.sg18928

end UniversalTensorSquare
end
end OAI
