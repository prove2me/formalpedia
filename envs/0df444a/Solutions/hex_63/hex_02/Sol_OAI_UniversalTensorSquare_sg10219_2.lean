-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10219
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.784943+00:00
-- url     : https://prove2.me/submissions/340e1623-7b80-4ad7-b896-3dceff992ab4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1331 _root_.OAI.UniversalTensorSquare.sg1334

end UniversalTensorSquare
end
end OAI
