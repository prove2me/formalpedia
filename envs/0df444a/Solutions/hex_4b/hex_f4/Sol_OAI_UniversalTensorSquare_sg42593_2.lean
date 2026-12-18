-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42593
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:04.020949+00:00
-- url     : https://prove2.me/submissions/5c7f4b72-db3f-4ef2-8906-6ef31d6c7f8b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710
import Theorems.hex_e1.hex_e2.Thm_OAI_UniversalTensorSquare_sg16479

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,12,7,6,6,6,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20710 _root_.OAI.UniversalTensorSquare.sg16479

end UniversalTensorSquare
end
end OAI
