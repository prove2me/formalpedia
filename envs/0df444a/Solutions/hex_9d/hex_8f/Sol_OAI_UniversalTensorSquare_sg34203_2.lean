-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34203
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:56.446485+00:00
-- url     : https://prove2.me/submissions/9911c084-fbe9-4322-9ffb-11d78b923e5a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_53.hex_29.Thm_OAI_UniversalTensorSquare_sg20852
import Theorems.hex_79.hex_6b.Thm_OAI_UniversalTensorSquare_sg15790

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,7,3,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20852 _root_.OAI.UniversalTensorSquare.sg15790

end UniversalTensorSquare
end
end OAI
