-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32670
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:37.837248+00:00
-- url     : https://prove2.me/submissions/ab114177-e7b4-4fd8-8145-7152e2783858

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_fe.hex_cc.Thm_OAI_UniversalTensorSquare_sg17208

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,10,8,5,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17208

end UniversalTensorSquare
end
end OAI
