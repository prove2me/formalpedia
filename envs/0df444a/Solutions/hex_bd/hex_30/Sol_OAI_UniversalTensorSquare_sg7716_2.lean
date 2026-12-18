-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7716
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:09.032484+00:00
-- url     : https://prove2.me/submissions/7bcd68ba-9a8f-4ffd-8228-6d0edb582c72

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_72.hex_22.Thm_OAI_UniversalTensorSquare_sg590
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg590 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI
