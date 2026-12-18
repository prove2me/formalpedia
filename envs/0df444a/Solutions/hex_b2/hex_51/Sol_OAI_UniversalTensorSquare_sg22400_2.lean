-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22400
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:08.852627+00:00
-- url     : https://prove2.me/submissions/38c3c471-988c-4917-bd2b-e62b709bec46

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151
import Theorems.hex_c3.hex_eb.Thm_OAI_UniversalTensorSquare_sg7711

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,9,8,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6151 _root_.OAI.UniversalTensorSquare.sg7711

end UniversalTensorSquare
end
end OAI
