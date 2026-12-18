-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9031
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:39.869488+00:00
-- url     : https://prove2.me/submissions/e29d949f-6a9d-437c-b003-736941287a06

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f3.hex_9a.Thm_OAI_UniversalTensorSquare_sg548
import Theorems.hex_90.hex_2a.Thm_OAI_UniversalTensorSquare_sg2374

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [5,4,4,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg548 _root_.OAI.UniversalTensorSquare.sg2374

end UniversalTensorSquare
end
end OAI
