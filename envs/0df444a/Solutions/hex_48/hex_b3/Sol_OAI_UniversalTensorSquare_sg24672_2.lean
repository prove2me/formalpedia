-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24672
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:46.445169+00:00
-- url     : https://prove2.me/submissions/75169f0f-b303-4b6e-a83c-abd36b89f4eb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_08.Thm_OAI_UniversalTensorSquare_sg8489
import Theorems.hex_18.hex_bb.Thm_OAI_UniversalTensorSquare_sg10215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,3,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8489 _root_.OAI.UniversalTensorSquare.sg10215

end UniversalTensorSquare
end
end OAI
