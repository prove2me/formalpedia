-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40585
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:14.977762+00:00
-- url     : https://prove2.me/submissions/0a247a41-0b89-4412-b282-1df942a06c79

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_89.Thm_OAI_UniversalTensorSquare_sg20515
import Theorems.hex_ba.hex_f1.Thm_OAI_UniversalTensorSquare_sg17842

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,6,5,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20515 _root_.OAI.UniversalTensorSquare.sg17842

end UniversalTensorSquare
end
end OAI
