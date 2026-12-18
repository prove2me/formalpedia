-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37909
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:33.443516+00:00
-- url     : https://prove2.me/submissions/ab3fbc2f-36c3-483f-b560-75a24d816929

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dd.Thm_OAI_UniversalTensorSquare_sg20712
import Theorems.hex_61.hex_63.Thm_OAI_UniversalTensorSquare_sg16279

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,7,6,6,6,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20712 _root_.OAI.UniversalTensorSquare.sg16279

end UniversalTensorSquare
end
end OAI
