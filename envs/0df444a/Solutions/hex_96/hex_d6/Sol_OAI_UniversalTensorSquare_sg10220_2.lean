-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10220
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.853675+00:00
-- url     : https://prove2.me/submissions/04b9fa19-e6c5-48bf-93b3-aa07cf2d4bac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_24.Thm_OAI_UniversalTensorSquare_sg1329
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1329 _root_.OAI.UniversalTensorSquare.sg1337

end UniversalTensorSquare
end
end OAI
