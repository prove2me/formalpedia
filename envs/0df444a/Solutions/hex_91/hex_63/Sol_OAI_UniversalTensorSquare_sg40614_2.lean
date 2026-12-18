-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40614
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:35.7388+00:00
-- url     : https://prove2.me/submissions/a57bf249-6b42-422e-a831-518d6d9d8e9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_ef.hex_3a.Thm_OAI_UniversalTensorSquare_sg18703

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,7,4,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20316 _root_.OAI.UniversalTensorSquare.sg18703

end UniversalTensorSquare
end
end OAI
