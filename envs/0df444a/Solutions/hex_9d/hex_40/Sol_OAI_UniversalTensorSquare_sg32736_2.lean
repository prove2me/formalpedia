-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32736
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:53.882689+00:00
-- url     : https://prove2.me/submissions/0d06d1f9-d5de-4d90-9151-5085b42ffb0a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_26.hex_69.Thm_OAI_UniversalTensorSquare_sg17229

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,9,9,8,8,7,5,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17229

end UniversalTensorSquare
end
end OAI
