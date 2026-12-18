-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10407
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:40.125422+00:00
-- url     : https://prove2.me/submissions/d9dee5c3-6f05-407e-99f5-0f507e465343

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,7,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1332 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI
