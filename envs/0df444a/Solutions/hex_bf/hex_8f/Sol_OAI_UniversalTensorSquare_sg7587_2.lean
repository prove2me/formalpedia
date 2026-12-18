-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7587
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:22.085719+00:00
-- url     : https://prove2.me/submissions/478cdb2f-2c37-4eaa-80c6-237e2bd794c4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_75.hex_90.Thm_OAI_UniversalTensorSquare_sg596
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,5,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg596 _root_.OAI.UniversalTensorSquare.sg1331

end UniversalTensorSquare
end
end OAI
