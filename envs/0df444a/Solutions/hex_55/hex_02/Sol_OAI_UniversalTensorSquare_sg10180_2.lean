-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10180
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.148376+00:00
-- url     : https://prove2.me/submissions/ecb6edae-5494-49b1-bc4d-3b4d1a38b216

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_87.hex_27.Thm_OAI_UniversalTensorSquare_sg1328
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [4,3,3,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1328 _root_.OAI.UniversalTensorSquare.sg1331

end UniversalTensorSquare
end
end OAI
