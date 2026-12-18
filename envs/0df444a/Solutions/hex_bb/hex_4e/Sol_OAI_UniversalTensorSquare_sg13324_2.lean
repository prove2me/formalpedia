-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13324
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.194068+00:00
-- url     : https://prove2.me/submissions/be8c574b-69ee-4313-8834-0a1519d014e8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_05.Thm_OAI_UniversalTensorSquare_sg1637
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [8,6,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1637 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
